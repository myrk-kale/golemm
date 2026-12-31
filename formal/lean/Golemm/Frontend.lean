import Golemm.Replay

namespace Golemm.Frontend

inductive SBinOp where
  | other
  | divNonZero
  | divUnchecked
  | leq
  | lss
  | land
  deriving DecidableEq, Repr

inductive SExpr where
  | zeroLit
  | constVal
  | varRead (r : Reg)
  | unary (x : SExpr)
  | binary (op : SBinOp) (x y : SExpr)
  | lenOf (r : Reg)
  | deref (p : Reg) (path : Path)
  | fieldRead (r : Reg) (path : Path)
  | indexConst (a : Reg) (j : Nat) (path : Path)
  | indexVar (a i : Reg) (path : Path)
  | mapLookup (m : Reg) (keyTag : Nat) (key : SExpr) (path : Path)
  | structNil
  | structCons (head tail : SExpr)
  deriving DecidableEq, Repr

inductive SLVal where
  | varField (r : Reg) (path : Path)
  | deref (p : Reg) (path : Path)
  | indexConst (a : Reg) (j : Nat) (path : Path)
  | indexVar (a i : Reg) (path : Path)
  | mapEntry (m : Reg) (keyTag : Nat) (key : SExpr) (path : Path)
  deriving DecidableEq, Repr

structure SArg where
  expr : SExpr
  sitePos : Nat
  deriving DecidableEq, Repr

inductive ArgMode where
  | data
  | borrow
  | channel
  deriving DecidableEq, Repr

inductive RetMode where
  | none
  | data
  | freshHandle
  | freshChannel
  deriving DecidableEq, Repr

structure Boundary where
  id : Nat
  argModes : List ArgMode
  variadic : Bool
  retMode : RetMode
  allowSpawn : Bool
  deriving DecidableEq, Repr

structure ExtSite where
  boundaryId : Nat
  actualRoles : List Nat
  retRole : Option Nat
  spawn : Bool
  deriving DecidableEq, Repr

inductive SRhs where
  | pure (e : SExpr)
  | allocNew
  | allocMake
  | append (src : Reg) (elem : SExpr)
  | recv (ch : Reg)
  | call (callee : Replay.Signature) (args : List SArg)
  | extCall (boundaryId : Nat) (args : List SArg)
  deriving DecidableEq, Repr

inductive SStmt where
  | nil
  | cons (head tail : SStmt)
  | block (body : SStmt)
  | varZero (dst : Reg)
  | varInit (dst : Reg) (rhs : SRhs)
  | assignVar (dst : Reg) (rhs : SRhs)
  | assignLVal (lhs : SLVal) (rhs : SExpr)
  | incDec (dst : Reg)
  | callStmt (callee : Replay.Signature) (args : List SArg)
  | goCall (callee : Replay.Signature) (args : List SArg)
  | extCallStmt (boundaryId : Nat) (args : List SArg)
  | goExtCall (boundaryId : Nat) (args : List SArg)
  | send (ch : Reg) (val : SExpr)
  | ret (val : Option SExpr)
  | ifElse (cond : SExpr) (thenB elseB : SStmt)
  | whileLoop (cond : Option SExpr) (body : SStmt)
  | countedLoop (counter base : Reg) (cond : SExpr) (body : SStmt)
  deriving DecidableEq, Repr

structure SFunc where
  sig : Replay.Signature
  params : List Reg
  body : SStmt
  deriving DecidableEq, Repr

structure SProg where
  funcs : List SFunc
  boundaries : List Boundary
  deriving DecidableEq, Repr

def tempOffset : Nat := 9223372036854775808

def kindRole : Kind → Nat
  | .channel => 2
  | .cell | .buffer | .dict _ => 1
  | _ => 0

def exprRole : SExpr → Nat
  | .varRead r => kindRole r.ty.kind
  | _ => 0

def tempReg (v : Reg) (pos : Nat) : Reg :=
  ⟨0, pos + tempOffset, v.ty⟩

def spawnReg (v : Reg) (pos : Nat) : Reg :=
  ⟨pos, v.name, v.ty⟩

def recognizeUpper : SExpr → Option (Reg × Reg)
  | .binary .lss (.varRead i) (.lenOf a) =>
    if i.ty.kind == .integer && Replay.seqKind a.ty.kind then some (i, a) else none
  | _ => none

def recognizeGuard : SExpr → Option (Reg × Reg)
  | .binary .land (.binary .leq .zeroLit (.varRead i)) rhs =>
    match recognizeUpper rhs with
    | some (i', a) => if i == i' then some (i, a) else none
    | none => none
  | _ => none

-- Purely structural fuel recursion so Lean's kernel reduces `balance` via `decide`.
def balanceFuel : Nat → List Replay.Plan → Replay.Plan
  | _, [] => .done
  | _, [p] => p
  | 0, p :: _ => p
  | fuel + 1, ps =>
    let half := ps.length / 2
    .seq (balanceFuel fuel (ps.take half)) (balanceFuel fuel (ps.drop half))

def balance (ps : List Replay.Plan) : Replay.Plan :=
  balanceFuel ps.length ps

def lowerExpr : SExpr → List Replay.Plan
  | .zeroLit | .constVal | .lenOf _ | .structNil => []
  | .varRead r =>
    if !Replay.refKind r.ty.kind && !Replay.seqKind r.ty.kind then
      [Replay.Plan.access r .direct [] false]
    else
      []
  | .unary x => lowerExpr x
  | .binary _ x y => lowerExpr x ++ lowerExpr y
  | .deref p path => [Replay.Plan.access p .direct path false]
  | .fieldRead r path => [Replay.Plan.access r .direct path false]
  | .indexConst a j path => [Replay.Plan.access a (.constant j) path false]
  | .indexVar a i path => [Replay.Plan.access a (.index i) path false]
  | .mapLookup m keyTag key path =>
    lowerExpr key ++ [Replay.Plan.access m (.lookup keyTag) path false]
  | .structCons h t => lowerExpr h ++ lowerExpr t

def lowerLVal : SLVal → List Replay.Plan
  | .varField r path => [Replay.Plan.access r .direct path true]
  | .deref p path => [Replay.Plan.access p .direct path true]
  | .indexConst a j path => [Replay.Plan.access a (.constant j) path true]
  | .indexVar a i path => [Replay.Plan.access a (.index i) path true]
  | .mapEntry m keyTag key path =>
    lowerExpr key ++ [Replay.Plan.access m (.lookup keyTag) path true]

def lowerArg (spawn : Bool) (a : SArg) : List Replay.Plan :=
  let base := lowerExpr a.expr
  match a.expr with
  | .varRead v =>
    if Replay.refKind v.ty.kind then
      if spawn then
        base ++ [.atom (.alias v (spawnReg v a.sitePos))]
      else
        base ++ [.atom (.alias v (tempReg v a.sitePos))]
    else
      base
  | _ => base

def lowerArgs (spawn : Bool) : List SArg → List Replay.Plan
  | [] => []
  | a :: as => lowerArg spawn a ++ lowerArgs spawn as

def lowerRhs (dst : Reg) : SRhs → List Replay.Plan
  | .pure e =>
    let base := lowerExpr e
    if Replay.refKind dst.ty.kind then
      match e with
      | .varRead src => base ++ [.atom (.alias src dst)]
      | _ => base ++ [.atom (.fresh dst)]
    else
      base ++ [.atom (.fresh dst)]
  | .allocNew => [.atom (.fresh dst)]
  | .allocMake => [.atom (.fresh dst)]
  | .append src elem => lowerExpr elem ++ [.append src dst]
  | .recv ch => [Replay.Plan.access ch .sync [] false, .atom (.fresh dst)]
  | .call _ args => lowerArgs false args ++ [.atom (.fresh dst)]
  | .extCall _ args => lowerArgs false args ++ [.atom (.fresh dst)]

def lowerStmt : SStmt → List Replay.Plan
  | .nil => []
  | .cons h t => lowerStmt h ++ lowerStmt t
  | .block body => lowerStmt body
  | .varZero dst => [.atom (.fresh dst)]
  | .varInit dst rhs => lowerRhs dst rhs
  | .assignVar dst rhs => lowerRhs dst rhs
  | .assignLVal lhs rhs => lowerExpr rhs ++ lowerLVal lhs
  | .incDec dst => [.atom (.fresh dst)]
  | .callStmt _ args => lowerArgs false args
  | .goCall _ args => lowerArgs true args
  | .extCallStmt _ args => lowerArgs false args
  | .goExtCall _ args => lowerArgs true args
  | .send ch val => lowerExpr val ++ [Replay.Plan.access ch .sync [] true]
  | .ret val =>
    let base := match val with
      | none => []
      | some e => lowerExpr e
    base ++ [.clear]
  | .ifElse cond thenB elseB =>
    let guardStep := match recognizeGuard cond with
      | some (i, a) => [.atom (.guard i a)]
      | none => []
    let yes := balance (guardStep ++ lowerStmt thenB)
    let no := balance (lowerStmt elseB)
    lowerExpr cond ++ [.choice yes no]
  | .whileLoop cond body =>
    let condSteps := match cond with
      | none => []
      | some e =>
        let g := match recognizeGuard e with
          | some (i, a) => [.atom (.guard i a)]
          | none => []
        lowerExpr e ++ g
    [.clear, .loop (balance (condSteps ++ lowerStmt body))]
  | .countedLoop counter base cond body =>
    let loopBody := balance (lowerExpr cond ++ [.atom (.test counter base)] ++
      lowerStmt body ++ [.atom (.inc counter)])
    [.clear, .atom (.fresh counter), .atom (.zero counter), .loop loopBody]

def lowerFunc (f : SFunc) : Replay.Plan :=
  balance (f.params.map (fun p => Replay.Plan.atom (.fresh p)) ++ lowerStmt f.body)

def callSite (callee : Replay.Signature) (args : List SArg) (spawn : Bool) : Replay.Site :=
  ⟨callee, args.map (fun a => exprRole a.expr), spawn⟩

def extSite (boundaryId : Nat) (args : List SArg) (retRole : Option Nat) (spawn : Bool) : ExtSite :=
  ⟨boundaryId, args.map (fun a => exprRole a.expr), retRole, spawn⟩

def lowerRhsCalls : SRhs → List Replay.Site
  | .call callee args => [callSite callee args false]
  | _ => []

def lowerStmtCalls : SStmt → List Replay.Site
  | .nil => []
  | .cons h t => lowerStmtCalls h ++ lowerStmtCalls t
  | .block body => lowerStmtCalls body
  | .varInit _ rhs | .assignVar _ rhs => lowerRhsCalls rhs
  | .callStmt callee args => [callSite callee args false]
  | .goCall callee args => [callSite callee args true]
  | .ifElse _ thenB elseB => lowerStmtCalls thenB ++ lowerStmtCalls elseB
  | .whileLoop _ body | .countedLoop _ _ _ body => lowerStmtCalls body
  | _ => []

def lowerCalls (p : SProg) : List Replay.Site :=
  p.funcs.flatMap (fun f => lowerStmtCalls f.body)

def lowerRhsExtCalls (dst : Reg) : SRhs → List ExtSite
  | .extCall bid args => [extSite bid args (some (kindRole dst.ty.kind)) false]
  | _ => []

def lowerStmtExtCalls : SStmt → List ExtSite
  | .nil => []
  | .cons h t => lowerStmtExtCalls h ++ lowerStmtExtCalls t
  | .block body => lowerStmtExtCalls body
  | .varInit dst rhs | .assignVar dst rhs => lowerRhsExtCalls dst rhs
  | .extCallStmt bid args => [extSite bid args none false]
  | .goExtCall bid args => [extSite bid args none true]
  | .ifElse _ thenB elseB => lowerStmtExtCalls thenB ++ lowerStmtExtCalls elseB
  | .whileLoop _ body | .countedLoop _ _ _ body => lowerStmtExtCalls body
  | _ => []

def lowerExtCalls (p : SProg) : List ExtSite :=
  p.funcs.flatMap (fun f => lowerStmtExtCalls f.body)

def progSigs (p : SProg) : List Replay.Signature :=
  p.funcs.map (fun f => f.sig)

-- Syntactic well-formedness rules verified directly on the Go-subset AST.
def checkExpr : SExpr → Bool
  | .zeroLit | .constVal | .varRead _ | .structNil => true
  | .unary x => checkExpr x
  | .binary op x y => (op != .divUnchecked) && checkExpr x && checkExpr y
  | .lenOf r =>
    match r.ty.kind with
    | .dict _ => true
    | k => Replay.seqKind k
  | .deref p _ => p.ty.kind == .cell
  | .fieldRead r _ => !Replay.refKind r.ty.kind
  | .indexConst _ _ _ | .indexVar _ _ _ => true
  | .mapLookup m keyTag key _ => (m.ty.kind == .dict keyTag) && checkExpr key
  | .structCons h t => checkExpr h && checkExpr t

def checkLVal : SLVal → Bool
  | .varField r _ => !Replay.refKind r.ty.kind
  | .deref p _ => p.ty.kind == .cell
  | .indexConst _ _ _ | .indexVar _ _ _ => true
  | .mapEntry m keyTag key _ => (m.ty.kind == .dict keyTag) && checkExpr key

def checkArgs : List SArg → Bool
  | [] => true
  | a :: as => checkExpr a.expr && checkArgs as

def checkRhs (dst : Reg) : SRhs → Bool
  | .pure e =>
    checkExpr e &&
    if Replay.refKind dst.ty.kind then
      match e with
      | .varRead src => src.ty == dst.ty
      | _ => false
    else
      true
  | .allocNew => dst.ty.kind == .cell
  | .allocMake =>
    match dst.ty.kind with
    | .buffer | .dict _ | .channel => true
    | _ => false
  | .append src elem =>
    checkExpr elem && src.ty.kind == .buffer && dst.ty == src.ty
  | .recv ch =>
    ch.ty.kind == .channel && !Replay.refKind dst.ty.kind
  | .call _ args => checkArgs args
  | .extCall _ args => checkArgs args

def noWriteTo (counter : Reg) : SStmt → Bool
  | .nil => true
  | .cons h t => noWriteTo counter h && noWriteTo counter t
  | .block body => noWriteTo counter body
  | .varZero dst | .varInit dst _ | .assignVar dst _ | .incDec dst => dst != counter
  | .assignLVal lhs _ =>
    match lhs with
    | .varField r _ => r != counter
    | _ => true
  | .ifElse _ thenB elseB => noWriteTo counter thenB && noWriteTo counter elseB
  | .whileLoop _ body => noWriteTo counter body
  | .countedLoop inner _ _ body => (inner != counter) && noWriteTo counter body
  | _ => true

def checkStmt : SStmt → Bool
  | .nil => true
  | .cons h t => checkStmt h && checkStmt t
  | .block body => checkStmt body
  | .varZero dst => !Replay.refKind dst.ty.kind
  | .varInit dst rhs | .assignVar dst rhs => checkRhs dst rhs
  | .assignLVal lhs rhs => checkExpr rhs && checkLVal lhs
  | .incDec dst => !Replay.refKind dst.ty.kind && !Replay.seqKind dst.ty.kind
  | .callStmt _ args | .goCall _ args => checkArgs args
  | .extCallStmt _ args | .goExtCall _ args => checkArgs args
  | .send ch val => ch.ty.kind == .channel && checkExpr val
  | .ret val =>
    match val with
    | none => true
    | some e => checkExpr e
  | .ifElse cond thenB elseB => checkExpr cond && checkStmt thenB && checkStmt elseB
  | .whileLoop cond body =>
    (match cond with | none => true | some e => checkExpr e) && checkStmt body
  | .countedLoop counter base cond body =>
    checkExpr cond &&
    (recognizeUpper cond == some (counter, base)) &&
    noWriteTo counter body &&
    checkStmt body

def checkFunc (f : SFunc) : Bool :=
  (f.sig.args == f.params.map (fun p => kindRole p.ty.kind)) &&
  checkStmt f.body &&
  (Replay.replay (lowerFunc f) {}).1

-- Trust boundary contract verification (S20).
def modeMatchesRole : ArgMode → Nat → Bool
  | .data, 0 => true
  | .borrow, 1 => true
  | .channel, 2 => true
  | _, _ => false

def argsMatchContract (b : Boundary) (actual : List Nat) : Bool :=
  if b.variadic then
    match b.argModes.reverse with
    | [] => false
    | last :: prefixRev =>
      let pre := prefixRev.reverse
      decide (pre.length ≤ actual.length) &&
      (List.zip pre actual).all (fun p => modeMatchesRole p.1 p.2) &&
      (actual.drop pre.length).all (modeMatchesRole last)
  else
    decide (actual.length = b.argModes.length) &&
    (List.zip b.argModes actual).all (fun p => modeMatchesRole p.1 p.2)

def retMatchesContract (b : Boundary) : Option Nat → Bool
  | none => true
  | some 0 => b.retMode == .data
  | some 1 => b.retMode == .freshHandle
  | some 2 => b.retMode == .freshChannel
  | some _ => false

def boundaryEntryOK (b : Boundary) (s : ExtSite) : Bool :=
  (b.id == s.boundaryId) &&
  argsMatchContract b s.actualRoles &&
  retMatchesContract b s.retRole &&
  (!s.spawn || (b.allowSpawn && s.actualRoles.all (fun k => k == 0 || k == 2)))

def checkBoundaries (bs : List Boundary) (sites : List ExtSite) : Bool :=
  sites.all fun s => bs.any fun b => boundaryEntryOK b s

def BoundaryAllows (b : Boundary) (s : ExtSite) : Prop :=
  argsMatchContract b s.actualRoles = true ∧
  retMatchesContract b s.retRole = true ∧
  (s.spawn = true → b.allowSpawn = true ∧ ∀ k ∈ s.actualRoles, k = 0 ∨ k = 2)

def BoundarySafe (bs : List Boundary) (sites : List ExtSite) : Prop :=
  ∀ s ∈ sites, ∃ b ∈ bs, b.id = s.boundaryId ∧ BoundaryAllows b s

theorem boundariesVerified (bs : List Boundary) (sites : List ExtSite)
    (h : checkBoundaries bs sites = true) : BoundarySafe bs sites := by
  intro s mem
  have hs := List.all_eq_true.mp h s mem
  obtain ⟨b, hb, ok⟩ := List.any_eq_true.mp hs
  simp only [boundaryEntryOK, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨b, hb, ok.1.1.1, ok.1.1.2, ok.1.2, ?_⟩
  intro yes
  have hsp := ok.2
  simp only [yes, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq] at hsp
  exact ⟨hsp.1, hsp.2⟩

-- Extraction fidelity theorems: go statements in the AST can never be dropped
-- or silently downgraded to synchronous calls.
theorem goCall_recorded (callee : Replay.Signature) (args : List SArg) :
    callSite callee args true ∈ lowerStmtCalls (.goCall callee args) := by
  simp [lowerStmtCalls]

theorem goExtCall_recorded (bid : Nat) (args : List SArg) :
    extSite bid args none true ∈ lowerStmtExtCalls (.goExtCall bid args) := by
  simp [lowerStmtExtCalls]

def checkProg (p : SProg) : Bool :=
  p.funcs.all checkFunc &&
  Replay.linked (progSigs p) (lowerCalls p) &&
  checkBoundaries p.boundaries (lowerExtCalls p)

theorem frontend_sound (p : SProg) (h : checkProg p = true) :
    (∀ f ∈ p.funcs, Replay.Safe (lowerFunc f)) ∧
    Replay.Closed (progSigs p) (lowerCalls p) ∧
    BoundarySafe p.boundaries (lowerExtCalls p) := by
  simp only [checkProg, Bool.and_eq_true] at h
  refine ⟨?_, Replay.linkage _ _ h.1.2, boundariesVerified _ _ h.2⟩
  intro f mem
  have hf := List.all_eq_true.mp h.1.1 f mem
  simp only [checkFunc, Bool.and_eq_true] at hf
  intro h_heap c s log exec
  exact Replay.certified (lowerFunc f) hf.2 exec

theorem goCall_no_private_escape (p : SProg) (h : checkProg p = true)
    {s : Replay.Site} (hs : s ∈ lowerCalls p) (hspawn : s.spawn = true) :
    s.callee.returns = false ∧ ∀ k ∈ s.actual, k = 0 ∨ k = 2 := by
  have closed := (frontend_sound p h).2.1
  exact (closed s hs).2.2 hspawn

theorem goExtCall_no_private_escape (p : SProg) (h : checkProg p = true)
    {s : ExtSite} (hs : s ∈ lowerExtCalls p) (hspawn : s.spawn = true) :
    ∃ b ∈ p.boundaries, b.id = s.boundaryId ∧ b.allowSpawn = true ∧
      ∀ k ∈ s.actualRoles, k = 0 ∨ k = 2 := by
  have bsafe := (frontend_sound p h).2.2
  obtain ⟨b, hb, hid, hallows⟩ := bsafe s hs
  obtain ⟨hsp, hroles⟩ := hallows.2.2 hspawn
  exact ⟨b, hb, hid, hsp, hroles⟩

def validateFrontend (p : SProg) (plans : List Replay.Plan)
    (calls : List Replay.Site) (exts : List ExtSite) : Bool :=
  checkProg p &&
  (plans == p.funcs.map lowerFunc) &&
  (calls == lowerCalls p) &&
  (exts == lowerExtCalls p)

theorem translation_valid (p : SProg) (plans : List Replay.Plan)
    (calls : List Replay.Site) (exts : List ExtSite)
    (h : validateFrontend p plans calls exts = true) :
    (∀ pl ∈ plans, Replay.Safe pl) ∧
    Replay.Closed (progSigs p) calls ∧
    BoundarySafe p.boundaries exts ∧
    plans = p.funcs.map lowerFunc ∧
    calls = lowerCalls p ∧
    exts = lowerExtCalls p := by
  simp only [validateFrontend, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hprog, hplans⟩, hcalls⟩, hexts⟩ := h
  obtain ⟨hsafe, hclosed, hbsafe⟩ := frontend_sound p hprog
  refine ⟨?_, hcalls ▸ hclosed, hexts ▸ hbsafe, hplans, hcalls, hexts⟩
  intro pl mem
  rw [hplans] at mem
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
  exact hsafe f hf

end Golemm.Frontend
