import Golemm.Replay

namespace Golemm.Frontend

inductive SBinOp where
  | other
  | divNonZero
  | divVar
  | divUnchecked
  | leq
  | lss
  | geq
  | gtr
  | eql
  | neq
  | land
  deriving DecidableEq, Repr

mutual
inductive SExpr where
  | zeroLit
  | oneLit
  | constVal
  | nilErr
  | varRead (r : Reg)
  | errMsg (errReg : Reg)
  | funcRef (sig : Replay.Signature)
  | methodCallback (recv : Reg) (sitePos : Nat) (sig : Replay.Signature)
  | closureCallback (captures : List (Reg × Nat)) (sig : Replay.Signature)
  | unary (x : SExpr)
  | convert (x : SExpr)
  | binary (op : SBinOp) (x y : SExpr)
  | lenOf (r : Reg)
  | capOf (r : Reg)
  | deref (p : Reg) (path : Path)
  | fieldRead (r : Reg) (path : Path)
  | fieldHandle (r : Reg) (sitePos : Nat) (role : Nat)
  | indexConst (a : Reg) (j : Nat) (path : Path)
  | indexZero (a : Reg) (path : Path)
  | indexVar (a i : Reg) (path : Path)
  | mapLookup (m : Reg) (keyTag : Nat) (key : SExpr) (path : Path)
  | structNil
  | structCons (head tail : SExpr)
  | structLit (role : Nat) (fields : SArgs)
  | sliceLit (elems : SArgs)
  | mapLit (entries : SArgs)
  | callExpr (callee : Replay.Signature) (args : SArgs) (retRole : Nat)
  | extCallExpr (boundaryId : Nat) (args : SArgs) (retRole : Nat)
  | allocExpr (args : SExpr) (role : Nat)

inductive SArgs where
  | nil
  | cons (expr : SExpr) (sitePos : Nat) (tail : SArgs)
end

inductive SLVal where
  | varField (r : Reg) (path : Path)
  | deref (p : Reg) (path : Path)
  | indexConst (a : Reg) (j : Nat) (path : Path)
  | indexZero (a : Reg) (path : Path)
  | indexVar (a i : Reg) (path : Path)
  | mapEntry (m : Reg) (keyTag : Nat) (key : SExpr) (path : Path)

inductive ArgMode where
  | data
  | read
  | borrow
  | move
  | channel
  | shared
  | callback
  deriving DecidableEq, Repr

inductive RetMode where
  | none
  | data
  | errVal
  | freshHandle
  | freshChannel
  | freshShared
  | fallibleHandle
  | fallibleChannel
  | fallibleShared
  deriving DecidableEq, Repr

structure Boundary where
  id : Nat
  argModes : List ArgMode
  variadic : Bool
  retModes : List RetMode
  allowSpawn : Bool
  deriving DecidableEq, Repr

structure ExtSite where
  boundaryId : Nat
  actualRoles : List Nat
  retRoles : List Nat
  callbacks : List Replay.Signature
  spawn : Bool
  deriving DecidableEq, Repr

inductive SRhs where
  | pure (e : SExpr)
  | allocNew
  | allocMake (args : SExpr)
  | bytesFromString (e : SExpr)
  | stringFromBytes (src : Reg) (sitePos : Nat)
  | copySlice (dst : Reg) (dstPos : Nat) (srcExpr : SExpr) (srcPos : Nat)
  | append (src : Reg) (elems : SExpr)
  | recv (ch : Reg)
  | recvOk (ch : Reg)
  | recvMove (ch : Reg)
  | recvMoveOk (ch : Reg)
  | mapLookupOk (m : Reg) (keyTag : Nat) (key : SExpr)
  | call (callee : Replay.Signature) (args : SArgs)
  | extCall (boundaryId : Nat) (args : SArgs)

inductive SStmt where
  | nil
  | cons (head tail : SStmt)
  | block (body : SStmt)
  | varZero (dst : Reg)
  | varInit (dst : Reg) (rhs : SRhs)
  | assignVar (dst : Reg) (rhs : SRhs)
  | multiAssign (dsts : List (Option Reg)) (rhs : SRhs)
  | assignLVal (lhs : SLVal) (rhs : SExpr)
  | assignFieldHandle (dst : Reg) (dstPos : Nat) (valExpr : SExpr) (valPos : Nat)
  | compound (dst : Reg) (rhs : SExpr)
  | compoundLVal (lhs : SLVal) (rhs : SExpr)
  | incDec (dst : Reg)
  | incDecLVal (lhs : SLVal)
  | deleteMap (m : Reg) (keyTag : Nat) (key : SExpr)
  | closeChan (ch : Reg)
  | clearCol (src : Reg) (sitePos : Nat)
  | copyStmt (dst : Reg) (dstPos : Nat) (srcExpr : SExpr) (srcPos : Nat)
  | callStmt (callee : Replay.Signature) (args : SArgs)
  | goCall (callee : Replay.Signature) (args : SArgs)
  | deferCall (callee : Replay.Signature) (args : SArgs)
  | extCallStmt (boundaryId : Nat) (args : SArgs)
  | goExtCall (boundaryId : Nat) (args : SArgs)
  | deferExtCall (boundaryId : Nat) (args : SArgs)
  | send (ch : Reg) (val : SExpr)
  | sendMove (ch src : Reg)
  | ret (vals : SExpr)
  | retCall (callee : Replay.Signature) (args : SArgs)
  | retExtCall (boundaryId : Nat) (args : SArgs) (retRoles : List Nat)
  | ifElse (cond : SExpr) (thenB elseB : SStmt)
  | switchStmt (tag : Option SExpr) (cases : SStmt)
  | caseBranch (conds : Option SExpr) (body next : SStmt)
  | whileLoop (cond : Option SExpr) (body : SStmt)
  | forLoop (init : SStmt) (cond : Option SExpr) (post body : SStmt)
  | countedLoop (counter base : Reg) (cond : SExpr) (body : SStmt)
  | rangeLoop (src : Option (Reg × Nat)) (intBound : Option SExpr) (keyReg valReg : Option Reg) (body : SStmt)
  | selectStmt (cases : SStmt)
  | selectRecv (ch : Reg) (dst : Option Reg) (body next : SStmt)
  | selectSend (ch : Reg) (val : SExpr) (body next : SStmt)
  | selectSendMove (ch src : Reg) (body next : SStmt)
  | selectDefault (body next : SStmt)
  | breakStmt
  | continueStmt

def SStmt.isNil : SStmt → Bool
  | .nil => true
  | _ => false

structure SFunc where
  sig : Replay.Signature
  params : List Reg
  body : SStmt

structure SProg where
  funcs : List SFunc
  boundaries : List Boundary

def zeroOffset : Nat := 4611686018427387904
def tempOffset : Nat := 9223372036854775808

def kindRole : Kind → Nat
  | .channel => 2
  | .cell | .buffer | .dict _ => 1
  | _ => 0

def isPrivateRef (r : Reg) : Bool :=
  Replay.refKind r.ty.kind && r.ty.kind != .channel

def exprRole : SExpr → Nat
  | .varRead r => kindRole r.ty.kind
  | .funcRef _ => 3
  | .methodCallback _ _ _ => 3
  | .closureCallback _ _ => 3
  | .fieldHandle _ _ role => role
  | .structLit role _ => role
  | .sliceLit _ => 1
  | .mapLit _ => 1
  | .callExpr _ _ retRole => retRole
  | .extCallExpr _ _ retRole => retRole
  | .allocExpr _ role => role
  | _ => 0

def argsRoles : SArgs → List Nat
  | .nil => []
  | .cons e _ rest => exprRole e :: argsRoles rest

def argCallbacks : SArgs → List Replay.Signature
  | .nil => []
  | .cons e _ rest =>
    match e with
    | .funcRef sig => sig :: argCallbacks rest
    | .methodCallback _ _ sig => sig :: argCallbacks rest
    | .closureCallback _ sig => sig :: argCallbacks rest
    | _ => argCallbacks rest

def argsAllRole (p : Nat → Bool) : SArgs → Bool
  | .nil => true
  | .cons e _ rest => p (exprRole e) && argsAllRole p rest

mutual
def exprHasPrivateVarRef : SExpr → Bool
  | .varRead r => isPrivateRef r
  | .fieldHandle _ _ role => role == 1
  | .unary x | .convert x => exprHasPrivateVarRef x
  | .binary _ x y => exprHasPrivateVarRef x || exprHasPrivateVarRef y
  | .mapLookup _ _ key _ => exprHasPrivateVarRef key
  | .structCons h t => exprHasPrivateVarRef h || exprHasPrivateVarRef t
  | .structLit _ fields => argsHavePrivateVarRef fields
  | .sliceLit elems => argsHavePrivateVarRef elems
  | .mapLit entries => argsHavePrivateVarRef entries
  | .callExpr _ args _ => argsHavePrivateVarRef args
  | .extCallExpr _ args _ => argsHavePrivateVarRef args
  | .allocExpr args _ => exprHasPrivateVarRef args
  | _ => false

def argsHavePrivateVarRef : SArgs → Bool
  | .nil => false
  | .cons e _ rest => exprHasPrivateVarRef e || argsHavePrivateVarRef rest
end

def zeroReg (a : Reg) : Reg :=
  ⟨a.thread, a.name + zeroOffset, ⟨.integer, .atom 2⟩⟩

def tempReg (v : Reg) (pos : Nat) : Reg :=
  ⟨0, pos + tempOffset, v.ty⟩

def spawnReg (v : Reg) (pos : Nat) : Reg :=
  ⟨pos, v.name, v.ty⟩

def listNth? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listNth? as n

def boundaryArgMode (bs : List Boundary) (bid : Nat) (idx : Nat) : ArgMode :=
  match bs.find? (fun b => b.id == bid) with
  | none => .data
  | some b =>
    match listNth? b.argModes idx with
    | some m => m
    | none =>
      if b.variadic then
        match b.argModes.reverse with
        | last :: _ => last
        | [] => .data
      else .data

def isFallibleRet : RetMode → Bool
  | .fallibleHandle | .fallibleChannel | .fallibleShared => true
  | _ => false

def findRetIdx (pred : RetMode → Bool) : Nat → List RetMode → Option Nat
  | _, [] => none
  | i, r :: rs => if pred r then some i else findRetIdx pred (i + 1) rs

def boundaryFallible (bs : List Boundary) (bid : Nat) : Option (Nat × Nat) :=
  match bs.find? (fun b => b.id == bid) with
  | none => none
  | some b =>
    match findRetIdx isFallibleRet 0 b.retModes, findRetIdx (· == .errVal) 0 b.retModes with
    | some hi, some ei => some (hi, ei)
    | _, _ => none

def boundaryHasFallible (bs : List Boundary) (bid : Nat) : Bool :=
  match bs.find? (fun b => b.id == bid) with
  | none => true
  | some b => b.retModes.any isFallibleRet

def recognizeLowerZero : SExpr → Option Reg
  | .binary .leq .zeroLit (.varRead i) => some i
  | .binary .geq (.varRead i) .zeroLit => some i
  | _ => none

def recognizeUpper : SExpr → Option (Reg × Reg)
  | .binary .lss (.varRead i) (.lenOf a) =>
    if i.ty.kind == .integer && Replay.seqKind a.ty.kind then some (i, a) else none
  | .binary .gtr (.lenOf a) (.varRead i) =>
    if i.ty.kind == .integer && Replay.seqKind a.ty.kind then some (i, a) else none
  | _ => none

def recognizeGuard : SExpr → Option (Reg × Reg)
  | .binary .land lhs rhs =>
    match recognizeLowerZero lhs, recognizeUpper rhs with
    | some i, some (i', a) => if i == i' then some (i, a) else none
    | _, _ =>
      match recognizeUpper lhs, recognizeLowerZero rhs with
      | some (i, a), some i' => if i == i' then some (i, a) else none
      | _, _ => none
  | _ => none

def recognizeNonEmpty : SExpr → Option Reg
  | .binary .gtr (.lenOf a) .zeroLit => if Replay.seqKind a.ty.kind then some a else none
  | .binary .lss .zeroLit (.lenOf a) => if Replay.seqKind a.ty.kind then some a else none
  | .binary .geq (.lenOf a) .oneLit => if Replay.seqKind a.ty.kind then some a else none
  | .binary .leq .oneLit (.lenOf a) => if Replay.seqKind a.ty.kind then some a else none
  | .binary .neq (.lenOf a) .zeroLit => if Replay.seqKind a.ty.kind then some a else none
  | .binary .neq .zeroLit (.lenOf a) => if Replay.seqKind a.ty.kind then some a else none
  | _ => none

def recognizeIsEmpty : SExpr → Option Reg
  | .binary .eql (.lenOf a) .zeroLit => if Replay.seqKind a.ty.kind then some a else none
  | .binary .eql .zeroLit (.lenOf a) => if Replay.seqKind a.ty.kind then some a else none
  | .binary .leq (.lenOf a) .zeroLit => if Replay.seqKind a.ty.kind then some a else none
  | .binary .lss (.lenOf a) .oneLit => if Replay.seqKind a.ty.kind then some a else none
  | _ => none

def recognizeNonZero : SExpr → Option Reg
  | .binary .neq (.varRead x) .zeroLit | .binary .neq .zeroLit (.varRead x)
  | .binary .gtr (.varRead x) .zeroLit | .binary .lss .zeroLit (.varRead x)
  | .binary .lss (.varRead x) .zeroLit | .binary .gtr .zeroLit (.varRead x)
  | .binary .geq (.varRead x) .oneLit  | .binary .leq .oneLit (.varRead x) =>
    if !Replay.refKind x.ty.kind then some x else none
  | _ => none

def recognizeIsZero : SExpr → Option Reg
  | .binary .eql (.varRead x) .zeroLit | .binary .eql .zeroLit (.varRead x) =>
    if !Replay.refKind x.ty.kind then some x else none
  | _ => none

def recognizeErrNonNil : SExpr → Option Reg
  | .binary .neq (.varRead e) .nilErr => some e
  | .binary .neq .nilErr (.varRead e) => some e
  | _ => none

def recognizeErrIsNil : SExpr → Option Reg
  | .binary .eql (.varRead e) .nilErr => some e
  | .binary .eql .nilErr (.varRead e) => some e
  | _ => none

def alwaysReturns : SStmt → Bool
  | .ret _ | .retCall _ _ | .retExtCall _ _ _ => true
  | .cons h t => alwaysReturns h || alwaysReturns t
  | .block b => alwaysReturns b
  | .ifElse _ t e => alwaysReturns t && alwaysReturns e
  | _ => false

def noWriteTo (target : Reg) : SStmt → Bool
  | .nil => true
  | .cons h t => noWriteTo target h && noWriteTo target t
  | .block body => noWriteTo target body
  | .varZero dst | .varInit dst _ | .assignVar dst _ | .compound dst _ | .incDec dst =>
    dst != target
  | .multiAssign dsts _ =>
    dsts.all fun o => match o with | none => true | some r => r != target
  | .assignLVal lhs _ | .compoundLVal lhs _ | .incDecLVal lhs =>
    match lhs with
    | .varField r _ => r != target
    | _ => true
  | .sendMove _ src => src != target
  | .ifElse _ thenB elseB => noWriteTo target thenB && noWriteTo target elseB
  | .switchStmt _ cases => noWriteTo target cases
  | .caseBranch _ body next => noWriteTo target body && noWriteTo target next
  | .whileLoop _ body => noWriteTo target body
  | .forLoop init _ post body =>
    noWriteTo target init && noWriteTo target post && noWriteTo target body
  | .countedLoop inner _ _ body => (inner != target) && noWriteTo target body
  | .rangeLoop _ _ k v body =>
    (match k with | none => true | some r => r != target) &&
    (match v with | none => true | some r => r != target) &&
    noWriteTo target body
  | .selectStmt cases => noWriteTo target cases
  | .selectRecv _ dst body next =>
    (match dst with | none => true | some r => r != target) &&
    noWriteTo target body && noWriteTo target next
  | .selectSend _ _ body next => noWriteTo target body && noWriteTo target next
  | .selectSendMove _ src body next => (src != target) && noWriteTo target body && noWriteTo target next
  | .selectDefault body next => noWriteTo target body && noWriteTo target next
  | _ => true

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

def lowerCapture (p : Reg × Nat) : List Replay.Plan :=
  let r := p.1
  let pos := p.2
  if Replay.refKind r.ty.kind then
    [.atom (.alias r (spawnReg r pos))]
  else if !Replay.seqKind r.ty.kind then
    [Replay.Plan.access r .direct [] false]
  else
    []

mutual
def lowerExpr (bs : List Boundary) : SExpr → List Replay.Plan
  | .zeroLit | .oneLit | .constVal | .nilErr | .funcRef _ | .lenOf _ | .capOf _ | .structNil => []
  | .varRead r =>
    if !Replay.refKind r.ty.kind && !Replay.seqKind r.ty.kind then
      [Replay.Plan.access r .direct [] false]
    else
      []
  | .errMsg e => [Replay.Plan.access e .direct [] false]
  | .methodCallback recv pos _ =>
    if Replay.refKind recv.ty.kind then
      [.atom (.alias recv (spawnReg recv pos))]
    else if !Replay.seqKind recv.ty.kind then
      [Replay.Plan.access recv .direct [] false]
    else
      []
  | .closureCallback captures _ => captures.flatMap lowerCapture
  | .unary x | .convert x => lowerExpr bs x
  | .binary _ x y => lowerExpr bs x ++ lowerExpr bs y
  | .deref p path => [Replay.Plan.access p .direct path false]
  | .fieldRead r path => [Replay.Plan.access r .direct path false]
  | .fieldHandle r pos _ => [.atom (.alias r (tempReg r pos))]
  | .indexConst a j path => [Replay.Plan.access a (.constant j) path false]
  | .indexZero a path => [Replay.Plan.access a (.index (zeroReg a)) path false]
  | .indexVar a i path => [Replay.Plan.access a (.index i) path false]
  | .mapLookup m keyTag key path =>
    lowerExpr bs key ++ [Replay.Plan.access m (.lookup keyTag) path false]
  | .structCons h t => lowerExpr bs h ++ lowerExpr bs t
  | .structLit _ fields => lowerArgs bs false true fields
  | .sliceLit elems => lowerArgs bs false true elems
  | .mapLit entries => lowerArgs bs false true entries
  | .callExpr _ args retRole => lowerArgs bs false (retRole == 1) args
  | .extCallExpr bid args _ => lowerExtArgs bs bid false 0 args
  | .allocExpr args _ => lowerExpr bs args

def lowerArgs (bs : List Boundary) (spawn : Bool) (mayAlias : Bool) : SArgs → List Replay.Plan
  | .nil => []
  | .cons e pos rest =>
    let base := lowerExpr bs e
    let extra :=
      match e with
      | .varRead v =>
        if Replay.refKind v.ty.kind then
          if spawn then [.atom (.alias v (spawnReg v pos))]
          else if mayAlias then [.atom (.alias v (tempReg v pos))]
          else [.atom (.borrow v)]
        else []
      | .fieldHandle r fpos _ =>
        if spawn then [.atom (.alias r (spawnReg r fpos))]
        else []
      | _ => []
    base ++ extra ++ lowerArgs bs spawn mayAlias rest

def lowerExtArgs (bs : List Boundary) (bid : Nat) (spawn : Bool) (idx : Nat) : SArgs → List Replay.Plan
  | .nil => []
  | .cons e pos rest =>
    let base := lowerExpr bs e
    let mode := boundaryArgMode bs bid idx
    let extra :=
      match e with
      | .varRead v =>
        if Replay.refKind v.ty.kind then
          if spawn then [.atom (.alias v (spawnReg v pos))]
          else if mode == .move && v.ty.kind != .channel then [.atom (.transferOut v)]
          else [.atom (.borrow v)]
        else []
      | .fieldHandle r fpos _ =>
        if spawn then [.atom (.alias r (spawnReg r fpos))]
        else []
      | _ => []
    base ++ extra ++ lowerExtArgs bs bid spawn (idx + 1) rest
end

def lowerArgExpr (bs : List Boundary) (spawn : Bool) (mayAlias : Bool) (e : SExpr) (pos : Nat) :
    List Replay.Plan :=
  let base := lowerExpr bs e
  match e with
  | .varRead v =>
    if Replay.refKind v.ty.kind then
      if spawn then base ++ [.atom (.alias v (spawnReg v pos))]
      else if mayAlias then base ++ [.atom (.alias v (tempReg v pos))]
      else base ++ [.atom (.borrow v)]
    else base
  | .fieldHandle r fpos _ =>
    if spawn then base ++ [.atom (.alias r (spawnReg r fpos))]
    else base
  | _ => base

def lowerLVal (bs : List Boundary) : SLVal → List Replay.Plan
  | .varField r path => [Replay.Plan.access r .direct path true]
  | .deref p path => [Replay.Plan.access p .direct path true]
  | .indexConst a j path => [Replay.Plan.access a (.constant j) path true]
  | .indexZero a path => [Replay.Plan.access a (.index (zeroReg a)) path true]
  | .indexVar a i path => [Replay.Plan.access a (.index i) path true]
  | .mapEntry m keyTag key path =>
    lowerExpr bs key ++ [Replay.Plan.access m (.lookup keyTag) path true]

def lowerRhs (bs : List Boundary) (dst : Reg) : SRhs → List Replay.Plan
  | .pure e =>
    let base := lowerExpr bs e
    if Replay.refKind dst.ty.kind then
      match e with
      | .varRead src => base ++ [.atom (.alias src dst)]
      | .fieldHandle _ _ _ =>
        if isPrivateRef dst then base ++ [.atom (.fresh dst), .atom (.alias dst dst)]
        else base ++ [.atom (.fresh dst)]
      | .structLit _ _ | .callExpr _ _ _ =>
        if isPrivateRef dst && exprHasPrivateVarRef e then
          base ++ [.atom (.fresh dst), .atom (.alias dst dst)]
        else
          base ++ [.atom (.fresh dst)]
      | _ => base ++ [.atom (.fresh dst)]
    else
      base ++ [.atom (.fresh dst)]
  | .allocNew => [.atom (.fresh dst)]
  | .allocMake args => lowerExpr bs args ++ [.atom (.fresh dst)]
  | .bytesFromString e => lowerExpr bs e ++ [.atom (.fresh dst)]
  | .stringFromBytes src _ =>
    [.atom (.borrow src), .atom (.fresh dst)]
  | .copySlice d _ srcExpr srcPos =>
    lowerArgExpr bs false false srcExpr srcPos ++ [.atom (.borrow d), .atom (.fresh dst)]
  | .append src elems => lowerExpr bs elems ++ [.append src dst]
  | .recv ch => [Replay.Plan.access ch .sync [] false, .atom (.fresh dst)]
  | .recvOk ch => [Replay.Plan.access ch .sync [] false, .atom (.fresh dst)]
  | .recvMove ch => [.atom (.recvMove ch dst)]
  | .recvMoveOk ch => [.atom (.recvMove ch dst)]
  | .mapLookupOk m keyTag key =>
    lowerExpr bs key ++ [Replay.Plan.access m (.lookup keyTag) [] false, .atom (.fresh dst)]
  | .call _ args =>
    let aliased := isPrivateRef dst && argsHavePrivateVarRef args
    lowerArgs bs false aliased args ++
      if aliased then [.atom (.fresh dst), .atom (.alias dst dst)] else [.atom (.fresh dst)]
  | .extCall bid args => lowerExtArgs bs bid false 0 args ++ [.atom (.fresh dst)]

def freshNonFallible (skipIdx : Option Nat) (markNonUnique : Bool) : Nat → List (Option Reg) → List Replay.Plan
  | _, [] => []
  | i, o :: rest =>
    let cur :=
      match o with
      | none => []
      | some r =>
        if skipIdx == some i then []
        else if markNonUnique && isPrivateRef r then [.atom (.fresh r), .atom (.alias r r)]
        else [.atom (.fresh r)]
    cur ++ freshNonFallible skipIdx markNonUnique (i + 1) rest

def hasPrivateRefDst (dsts : List (Option Reg)) : Bool :=
  dsts.any fun o => match o with | none => false | some r => isPrivateRef r

def lowerMultiRhs (bs : List Boundary) (dsts : List (Option Reg)) (rhs : SRhs) :
    List Replay.Plan × Option (Nat × Nat) :=
  match rhs with
  | .call _ args =>
    let aliased := hasPrivateRefDst dsts && argsHavePrivateVarRef args
    (lowerArgs bs false aliased args ++ freshNonFallible none aliased 0 dsts, none)
  | .extCall bid args =>
    let fallible := boundaryFallible bs bid
    let skipIdx := fallible.map (fun p => p.1)
    (lowerExtArgs bs bid false 0 args ++ freshNonFallible skipIdx false 0 dsts, fallible)
  | .mapLookupOk m keyTag key =>
    (lowerExpr bs key ++ [Replay.Plan.access m (.lookup keyTag) [] false] ++ freshNonFallible none false 0 dsts, none)
  | .recvOk ch =>
    ([Replay.Plan.access ch .sync [] false] ++ freshNonFallible none false 0 dsts, none)
  | .recvMoveOk ch =>
    match dsts with
    | some h :: rest =>
      ([.atom (.recvMove ch h)] ++ freshNonFallible none false 1 rest, none)
    | none :: rest =>
      ([Replay.Plan.access ch .sync [] false] ++ freshNonFallible none false 1 rest, none)
    | [] => ([Replay.Plan.access ch .sync [] false], none)
  | _ => ([], none)

structure FlowCtx where
  nonNil : List Reg := []
  nonZero : List Reg := []
  pending : List (Reg × Reg) := []
  deriving DecidableEq, Repr

def FlowCtx.killReg (ctx : FlowCtx) (r : Reg) : FlowCtx :=
  { nonNil := ctx.nonNil.filter (· != r)
    nonZero := ctx.nonZero.filter (· != r)
    pending := ctx.pending.filter fun p => p.1 != r && p.2 != r }

def FlowCtx.killRegs (ctx : FlowCtx) : List (Option Reg) → FlowCtx
  | [] => ctx
  | none :: rest => ctx.killRegs rest
  | some r :: rest => (ctx.killReg r).killRegs rest

def FlowCtx.activateFor (ctx : FlowCtx) (errReg : Reg) : List Replay.Plan × FlowCtx :=
  let ready := (ctx.pending.filter fun p => p.1 == errReg).map fun p => Replay.Plan.atom (.fresh p.2)
  (ready, { ctx with pending := ctx.pending.filter fun p => p.1 != errReg })

def FlowCtx.addNonNil (ctx : FlowCtx) (errReg : Reg) : FlowCtx :=
  { ctx with nonNil := errReg :: ctx.nonNil }

def FlowCtx.addNonZero (ctx : FlowCtx) (r : Reg) : FlowCtx :=
  { ctx with nonZero := r :: ctx.nonZero }

def FlowCtx.keepUnmodified (ctx : FlowCtx) (s1 s2 : SStmt) : List (Reg × Reg) :=
  ctx.pending.filter fun p =>
    noWriteTo p.1 s1 && noWriteTo p.1 s2 && noWriteTo p.2 s1 && noWriteTo p.2 s2

def nonEmptyGuard (opt : Option Reg) : List Replay.Plan :=
  match opt with
  | some a => [.atom (.fresh (zeroReg a)), .atom (.guard (zeroReg a) a)]
  | none => []

def lowerCases (bs : List Boundary) : FlowCtx → SStmt → Replay.Plan
  | ctx, .caseBranch conds body next =>
    let condSteps := match conds with | none => [] | some e => lowerExpr bs e
    let (bodySteps, _) := lowerStmtFlow bs ctx body
    let yes := balance (condSteps ++ bodySteps)
    let no := lowerCases bs ctx next
    .choice yes no
  | _, _ => .done
where
  lowerStmtFlow (bs : List Boundary) (ctx : FlowCtx) : SStmt → List Replay.Plan × FlowCtx
    | .nil => ([], ctx)
    | .cons h t =>
      let (p1, c1) := lowerStmtFlow bs ctx h
      let (p2, c2) := lowerStmtFlow bs c1 t
      (p1 ++ p2, c2)
    | .block body =>
      let (p, c1) := lowerStmtFlow bs ctx body
      (p, { nonNil := c1.nonNil, nonZero := c1.nonZero, pending := c1.pending })
    | .varZero dst => ([.atom (.fresh dst)], ctx.killReg dst)
    | .varInit dst rhs => (lowerRhs bs dst rhs, ctx.killReg dst)
    | .assignVar dst rhs => (lowerRhs bs dst rhs, ctx.killReg dst)
    | .multiAssign dsts rhs =>
      let (steps, fallible) := lowerMultiRhs bs dsts rhs
      let killed := ctx.killRegs dsts
      let nextPending :=
        match fallible with
        | some (hIdx, eIdx) =>
          match listNth? dsts hIdx, listNth? dsts eIdx with
          | some (some hReg), some (some eReg) => (eReg, hReg) :: killed.pending
          | _, _ => killed.pending
        | none => killed.pending
      (steps, { killed with pending := nextPending })
    | .assignLVal lhs rhs => (lowerExpr bs rhs ++ lowerLVal bs lhs, ctx)
    | .assignFieldHandle dst dstPos valExpr valPos =>
      (lowerArgExpr bs false true valExpr valPos ++ [.atom (.alias dst (tempReg dst dstPos))], ctx)
    | .compound dst rhs =>
      (lowerExpr bs rhs ++ lowerExpr bs (.varRead dst) ++ [.atom (.fresh dst)], ctx.killReg dst)
    | .compoundLVal lhs rhs => (lowerExpr bs rhs ++ lowerLVal bs lhs, ctx)
    | .incDec dst => ([.atom (.fresh dst)], ctx.killReg dst)
    | .incDecLVal lhs => (lowerLVal bs lhs, ctx)
    | .deleteMap m keyTag key =>
      (lowerExpr bs key ++ [Replay.Plan.access m (.lookup keyTag) [] true], ctx)
    | .closeChan ch => ([Replay.Plan.access ch .sync [] true], ctx)
    | .clearCol src _ => ([.atom (.borrow src)], ctx)
    | .copyStmt d _ srcExpr srcPos =>
      (lowerArgExpr bs false false srcExpr srcPos ++ [.atom (.borrow d)], ctx)
    | .callStmt _ args => (lowerArgs bs false false args, ctx)
    | .goCall _ args => (lowerArgs bs true false args, ctx)
    | .deferCall _ args => (lowerArgs bs false false args, ctx)
    | .extCallStmt bid args => (lowerExtArgs bs bid false 0 args, ctx)
    | .goExtCall bid args => (lowerExtArgs bs bid true 0 args, ctx)
    | .deferExtCall bid args => (lowerExtArgs bs bid false 0 args, ctx)
    | .send ch val => (lowerExpr bs val ++ [Replay.Plan.access ch .sync [] true], ctx)
    | .sendMove ch src => ([.atom (.move ch src)], ctx.killReg src)
    | .ret vals => (lowerExpr bs vals ++ [.clear], {})
    | .retCall _ args => (lowerArgs bs false false args ++ [.clear], {})
    | .retExtCall bid args _ => (lowerExtArgs bs bid false 0 args ++ [.clear], {})
    | .ifElse cond thenB elseB =>
      let guardStep := match recognizeGuard cond with
        | some (i, a) => [.atom (.guard i a)]
        | none => []
      let nonEmptyThen := nonEmptyGuard (recognizeNonEmpty cond)
      let (thenAct, thenCtx0) :=
        match recognizeErrIsNil cond with
        | some e => ctx.activateFor e
        | none => ([], ctx)
      let thenCtx1 :=
        match recognizeErrNonNil cond with
        | some e => thenCtx0.addNonNil e
        | none => thenCtx0
      let thenCtx :=
        match recognizeNonZero cond with
        | some x => thenCtx1.addNonZero x
        | none => thenCtx1
      let nonEmptyElse :=
        if elseB.isNil then [] else nonEmptyGuard (recognizeIsEmpty cond)
      let (elseAct, elseCtx0) :=
        if elseB.isNil then
          ([], ctx)
        else
          match recognizeErrNonNil cond with
          | some e => ctx.activateFor e
          | none => ([], ctx)
      let elseCtx1 :=
        match recognizeErrIsNil cond with
        | some e => elseCtx0.addNonNil e
        | none => elseCtx0
      let elseCtx :=
        match recognizeIsZero cond with
        | some x => elseCtx1.addNonZero x
        | none => elseCtx1
      let (thenSteps, _) := lowerStmtFlow bs thenCtx thenB
      let (elseSteps, _) := lowerStmtFlow bs elseCtx elseB
      let yes := balance (guardStep ++ nonEmptyThen ++ thenAct ++ thenSteps)
      let no := balance (nonEmptyElse ++ elseAct ++ elseSteps)
      let basePending := ctx.keepUnmodified thenB elseB
      let (postAct, postCtx0) :=
        if elseB.isNil && alwaysReturns thenB then
          let nePost := nonEmptyGuard (recognizeIsEmpty cond)
          let nzPost := match recognizeIsZero cond with | some x => [x] | none => []
          match recognizeErrNonNil cond with
          | some e =>
            let (act, c1) := ({ nonNil := [], nonZero := nzPost, pending := basePending } : FlowCtx).activateFor e
            (nePost ++ act, c1)
          | none =>
            match recognizeErrIsNil cond with
            | some e => (nePost, { nonNil := [e], nonZero := nzPost, pending := basePending })
            | none => (nePost, { nonNil := [], nonZero := nzPost, pending := basePending })
        else
          ([], { nonNil := [], nonZero := [], pending := basePending })
      (lowerExpr bs cond ++ [.choice yes no] ++ postAct, postCtx0)
    | .switchStmt tag cases =>
      let tagSteps := match tag with | none => [] | some e => lowerExpr bs e
      let choicePlan := lowerCases bs ctx cases
      let basePending := ctx.keepUnmodified cases .nil
      (tagSteps ++ [choicePlan], { nonNil := [], nonZero := [], pending := basePending })
    | .caseBranch _ _ _ => ([], ctx)
    | .whileLoop cond body =>
      let condSteps := match cond with
        | none => []
        | some e =>
          let g := match recognizeGuard e with
            | some (i, a) => [.atom (.guard i a)]
            | none => []
          let ne := nonEmptyGuard (recognizeNonEmpty e)
          lowerExpr bs e ++ g ++ ne
      let (bodySteps, _) := lowerStmtFlow bs {} body
      ([.clear, .loop (balance (condSteps ++ bodySteps))], {})
    | .forLoop init cond post body =>
      let (initSteps, _) := lowerStmtFlow bs ctx init
      let condSteps := match cond with
        | none => []
        | some e =>
          let g := match recognizeGuard e with
            | some (i, a) => [.atom (.guard i a)]
            | none => []
          let ne := nonEmptyGuard (recognizeNonEmpty e)
          lowerExpr bs e ++ g ++ ne
      let (bodySteps, _) := lowerStmtFlow bs {} body
      let (postSteps, _) := lowerStmtFlow bs {} post
      (initSteps ++ [.clear, .loop (balance (condSteps ++ bodySteps ++ postSteps))], {})
    | .countedLoop counter base cond body =>
      let (bodySteps, _) := lowerStmtFlow bs {} body
      let loopBody := balance (lowerExpr bs cond ++ [.atom (.test counter base)] ++
        bodySteps ++ [.atom (.inc counter)])
      ([.clear, .atom (.fresh counter), .atom (.zero counter), .loop loopBody], {})
    | .rangeLoop src intBound keyReg valReg body =>
      let vFresh := match valReg with | none => [] | some r => [.atom (.fresh r)]
      let (bodySteps, _) := lowerStmtFlow bs {} body
      match src with
      | some (r, _) =>
        if r.ty.kind == .channel then
          let recvStep :=
            match keyReg with
            | some k =>
              if isPrivateRef k then [.atom (.recvMove r k)]
              else [Replay.Plan.access r .sync [] false, .atom (.fresh k)]
            | none => [Replay.Plan.access r .sync [] false]
          ([.clear, .loop (balance (recvStep ++ bodySteps))], {})
        else
          let kFresh := match keyReg with | none => [] | some k => [.atom (.fresh k)]
          let srcCheck :=
            if Replay.refKind r.ty.kind then
              [.atom (.borrow r)]
            else
              []
          (srcCheck ++ [.clear, .loop (balance (kFresh ++ vFresh ++ bodySteps))], {})
      | none =>
        let kFresh := match keyReg with | none => [] | some k => [.atom (.fresh k)]
        let boundSteps := match intBound with | none => [] | some e => lowerExpr bs e
        (boundSteps ++ [.clear, .loop (balance (kFresh ++ bodySteps))], {})
    | .selectStmt cases =>
      let choicePlan := lowerSelect bs ctx cases
      let basePending := ctx.keepUnmodified cases .nil
      ([choicePlan], { nonNil := [], nonZero := [], pending := basePending })
    | .selectRecv _ _ _ _ | .selectSend _ _ _ _ | .selectSendMove _ _ _ _ | .selectDefault _ _ => ([], ctx)
    | .breakStmt | .continueStmt => ([.clear], {})
  lowerSelect (bs : List Boundary) (ctx : FlowCtx) : SStmt → Replay.Plan
    | .selectRecv ch dst body next =>
      let recvSteps :=
        match dst with
        | some r =>
          if isPrivateRef r then [.atom (.recvMove ch r)]
          else [Replay.Plan.access ch .sync [] false, .atom (.fresh r)]
        | none => [Replay.Plan.access ch .sync [] false]
      let nextCtx := match dst with | none => ctx | some r => ctx.killReg r
      let (bodySteps, _) := lowerStmtFlow bs nextCtx body
      let branch := balance (recvSteps ++ bodySteps)
      match next with
      | .nil => branch
      | _ => .choice branch (lowerSelect bs ctx next)
    | .selectSend ch val body next =>
      let sendSteps := lowerExpr bs val ++ [Replay.Plan.access ch .sync [] true]
      let (bodySteps, _) := lowerStmtFlow bs ctx body
      let branch := balance (sendSteps ++ bodySteps)
      match next with
      | .nil => branch
      | _ => .choice branch (lowerSelect bs ctx next)
    | .selectSendMove ch src body next =>
      let sendSteps := [.atom (.move ch src)]
      let (bodySteps, _) := lowerStmtFlow bs (ctx.killReg src) body
      let branch := balance (sendSteps ++ bodySteps)
      match next with
      | .nil => branch
      | _ => .choice branch (lowerSelect bs ctx next)
    | .selectDefault body next =>
      let (bodySteps, _) := lowerStmtFlow bs ctx body
      let branch := balance bodySteps
      match next with
      | .nil => branch
      | _ => .choice branch (lowerSelect bs ctx next)
    | _ => .done

def lowerStmt (bs : List Boundary) (s : SStmt) : List Replay.Plan :=
  (lowerCases.lowerStmtFlow bs {} s).1

-- Role-1 parameters are borrowed (active, non-unique) so a callee cannot move a caller's handle.
def lowerParam (p : Reg) : List Replay.Plan :=
  if isPrivateRef p then
    [.atom (.fresh p), .atom (.alias p p)]
  else
    [.atom (.fresh p)]

def lowerFunc (bs : List Boundary) (f : SFunc) : Replay.Plan :=
  balance (f.params.flatMap lowerParam ++ lowerStmt bs f.body)

def callSite (callee : Replay.Signature) (args : SArgs) (spawn : Bool) : Replay.Site :=
  ⟨callee, argsRoles args, spawn⟩

def extSite (boundaryId : Nat) (args : SArgs) (retRoles : List Nat) (spawn : Bool) : ExtSite :=
  ⟨boundaryId, argsRoles args, retRoles, argCallbacks args, spawn⟩

mutual
def lowerExprCalls : SExpr → List Replay.Site
  | .unary x | .convert x => lowerExprCalls x
  | .binary _ x y => lowerExprCalls x ++ lowerExprCalls y
  | .mapLookup _ _ key _ => lowerExprCalls key
  | .structCons h t => lowerExprCalls h ++ lowerExprCalls t
  | .structLit _ fields => lowerArgsCalls fields
  | .sliceLit elems => lowerArgsCalls elems
  | .mapLit entries => lowerArgsCalls entries
  | .callExpr callee args _ => lowerArgsCalls args ++ [callSite callee args false]
  | .extCallExpr _ args _ => lowerArgsCalls args
  | .allocExpr args _ => lowerExprCalls args
  | _ => []

def lowerArgsCalls : SArgs → List Replay.Site
  | .nil => []
  | .cons e _ rest => lowerExprCalls e ++ lowerArgsCalls rest
end

def lowerLValCalls : SLVal → List Replay.Site
  | .mapEntry _ _ key _ => lowerExprCalls key
  | _ => []

def lowerRhsCalls : SRhs → List Replay.Site
  | .pure e => lowerExprCalls e
  | .allocMake args | .bytesFromString args | .append _ args => lowerExprCalls args
  | .copySlice _ _ srcExpr _ => lowerExprCalls srcExpr
  | .mapLookupOk _ _ key => lowerExprCalls key
  | .call callee args => lowerArgsCalls args ++ [callSite callee args false]
  | .extCall _ args => lowerArgsCalls args
  | _ => []

def lowerStmtCalls : SStmt → List Replay.Site
  | .nil => []
  | .cons h t => lowerStmtCalls h ++ lowerStmtCalls t
  | .block body => lowerStmtCalls body
  | .varInit _ rhs | .assignVar _ rhs | .multiAssign _ rhs => lowerRhsCalls rhs
  | .assignLVal lhs rhs | .compoundLVal lhs rhs => lowerExprCalls rhs ++ lowerLValCalls lhs
  | .assignFieldHandle _ _ valExpr _ => lowerExprCalls valExpr
  | .compound _ rhs => lowerExprCalls rhs
  | .incDecLVal lhs => lowerLValCalls lhs
  | .deleteMap _ _ key => lowerExprCalls key
  | .copyStmt _ _ srcExpr _ => lowerExprCalls srcExpr
  | .callStmt callee args => lowerArgsCalls args ++ [callSite callee args false]
  | .goCall callee args => lowerArgsCalls args ++ [callSite callee args true]
  | .deferCall callee args => lowerArgsCalls args ++ [callSite callee args false]
  | .extCallStmt _ args | .goExtCall _ args | .deferExtCall _ args => lowerArgsCalls args
  | .send _ val => lowerExprCalls val
  | .ret vals => lowerExprCalls vals
  | .retCall callee args => lowerArgsCalls args ++ [callSite callee args false]
  | .retExtCall _ args _ => lowerArgsCalls args
  | .ifElse cond thenB elseB => lowerExprCalls cond ++ lowerStmtCalls thenB ++ lowerStmtCalls elseB
  | .switchStmt tag cases =>
    (match tag with | none => [] | some e => lowerExprCalls e) ++ lowerStmtCalls cases
  | .caseBranch conds body next =>
    (match conds with | none => [] | some e => lowerExprCalls e) ++ lowerStmtCalls body ++ lowerStmtCalls next
  | .whileLoop cond body =>
    (match cond with | none => [] | some e => lowerExprCalls e) ++ lowerStmtCalls body
  | .countedLoop _ _ cond body => lowerExprCalls cond ++ lowerStmtCalls body
  | .rangeLoop _ intBound _ _ body =>
    (match intBound with | none => [] | some e => lowerExprCalls e) ++ lowerStmtCalls body
  | .forLoop init cond post body =>
    lowerStmtCalls init ++
    (match cond with | none => [] | some e => lowerExprCalls e) ++
    lowerStmtCalls body ++ lowerStmtCalls post
  | .selectStmt cases => lowerStmtCalls cases
  | .selectRecv _ _ body next => lowerStmtCalls body ++ lowerStmtCalls next
  | .selectSend _ val body next => lowerExprCalls val ++ lowerStmtCalls body ++ lowerStmtCalls next
  | .selectSendMove _ _ body next => lowerStmtCalls body ++ lowerStmtCalls next
  | .selectDefault body next => lowerStmtCalls body ++ lowerStmtCalls next
  | _ => []

def lowerCalls (p : SProg) : List Replay.Site :=
  p.funcs.flatMap (fun f => lowerStmtCalls f.body)

def optRegRole : Option Reg → Nat
  | none => 0
  | some r => kindRole r.ty.kind

mutual
def lowerExprExtCalls : SExpr → List ExtSite
  | .unary x | .convert x => lowerExprExtCalls x
  | .binary _ x y => lowerExprExtCalls x ++ lowerExprExtCalls y
  | .mapLookup _ _ key _ => lowerExprExtCalls key
  | .structCons h t => lowerExprExtCalls h ++ lowerExprExtCalls t
  | .structLit _ fields => lowerArgsExtCalls fields
  | .sliceLit elems => lowerArgsExtCalls elems
  | .mapLit entries => lowerArgsExtCalls entries
  | .callExpr _ args _ => lowerArgsExtCalls args
  | .extCallExpr bid args retRole => lowerArgsExtCalls args ++ [extSite bid args [retRole] false]
  | .allocExpr args _ => lowerExprExtCalls args
  | _ => []

def lowerArgsExtCalls : SArgs → List ExtSite
  | .nil => []
  | .cons e _ rest => lowerExprExtCalls e ++ lowerArgsExtCalls rest
end

def lowerLValExtCalls : SLVal → List ExtSite
  | .mapEntry _ _ key _ => lowerExprExtCalls key
  | _ => []

def lowerRhsExtCalls (retRoles : List Nat) : SRhs → List ExtSite
  | .pure e => lowerExprExtCalls e
  | .allocMake args | .bytesFromString args | .append _ args => lowerExprExtCalls args
  | .copySlice _ _ srcExpr _ => lowerExprExtCalls srcExpr
  | .mapLookupOk _ _ key => lowerExprExtCalls key
  | .call _ args => lowerArgsExtCalls args
  | .extCall bid args => lowerArgsExtCalls args ++ [extSite bid args retRoles false]
  | _ => []

def lowerStmtExtCalls : SStmt → List ExtSite
  | .nil => []
  | .cons h t => lowerStmtExtCalls h ++ lowerStmtExtCalls t
  | .block body => lowerStmtExtCalls body
  | .varInit dst rhs | .assignVar dst rhs =>
    lowerRhsExtCalls [kindRole dst.ty.kind] rhs
  | .multiAssign dsts rhs =>
    lowerRhsExtCalls (dsts.map optRegRole) rhs
  | .assignLVal lhs rhs | .compoundLVal lhs rhs => lowerExprExtCalls rhs ++ lowerLValExtCalls lhs
  | .assignFieldHandle _ _ valExpr _ => lowerExprExtCalls valExpr
  | .compound _ rhs => lowerExprExtCalls rhs
  | .incDecLVal lhs => lowerLValExtCalls lhs
  | .deleteMap _ _ key => lowerExprExtCalls key
  | .copyStmt _ _ srcExpr _ => lowerExprExtCalls srcExpr
  | .callStmt _ args | .goCall _ args | .deferCall _ args => lowerArgsExtCalls args
  | .extCallStmt bid args => lowerArgsExtCalls args ++ [extSite bid args [] false]
  | .goExtCall bid args => lowerArgsExtCalls args ++ [extSite bid args [] true]
  | .deferExtCall bid args => lowerArgsExtCalls args ++ [extSite bid args [] false]
  | .send _ val => lowerExprExtCalls val
  | .ret vals => lowerExprExtCalls vals
  | .retCall _ args => lowerArgsExtCalls args
  | .retExtCall bid args retRoles => lowerArgsExtCalls args ++ [extSite bid args retRoles false]
  | .ifElse cond thenB elseB => lowerExprExtCalls cond ++ lowerStmtExtCalls thenB ++ lowerStmtExtCalls elseB
  | .switchStmt tag cases =>
    (match tag with | none => [] | some e => lowerExprExtCalls e) ++ lowerStmtExtCalls cases
  | .caseBranch conds body next =>
    (match conds with | none => [] | some e => lowerExprExtCalls e) ++ lowerStmtExtCalls body ++ lowerStmtExtCalls next
  | .whileLoop cond body =>
    (match cond with | none => [] | some e => lowerExprExtCalls e) ++ lowerStmtExtCalls body
  | .countedLoop _ _ cond body => lowerExprExtCalls cond ++ lowerStmtExtCalls body
  | .rangeLoop _ intBound _ _ body =>
    (match intBound with | none => [] | some e => lowerExprExtCalls e) ++ lowerStmtExtCalls body
  | .forLoop init cond post body =>
    lowerStmtExtCalls init ++
    (match cond with | none => [] | some e => lowerExprExtCalls e) ++
    lowerStmtExtCalls body ++ lowerStmtExtCalls post
  | .selectStmt cases => lowerStmtExtCalls cases
  | .selectRecv _ _ body next => lowerStmtExtCalls body ++ lowerStmtExtCalls next
  | .selectSend _ val body next => lowerExprExtCalls val ++ lowerStmtExtCalls body ++ lowerStmtExtCalls next
  | .selectSendMove _ _ body next => lowerStmtExtCalls body ++ lowerStmtExtCalls next
  | .selectDefault body next => lowerStmtExtCalls body ++ lowerStmtExtCalls next
  | _ => []

def lowerExtCalls (p : SProg) : List ExtSite :=
  p.funcs.flatMap (fun f => lowerStmtExtCalls f.body)

def progSigs (p : SProg) : List Replay.Signature :=
  p.funcs.map (fun f => f.sig)

-- Syntactic well-formedness + non-nil error + non-zero divisor + move + closure capture checks.
def checkMoveExpr (e : SExpr) : Bool :=
  match e with
  | .varRead _ => true
  | _ => !exprHasPrivateVarRef e

mutual
def checkExpr (bs : List Boundary) (ctx : FlowCtx) : SExpr → Bool
  | .zeroLit | .oneLit | .constVal | .nilErr | .varRead _ | .funcRef _ | .structNil => true
  | .errMsg e => ctx.nonNil.any (· == e)
  | .methodCallback recv _ _ => kindRole recv.ty.kind == 0 || kindRole recv.ty.kind == 2
  | .closureCallback captures _ =>
    captures.all fun p => kindRole p.1.ty.kind == 0 || kindRole p.1.ty.kind == 2
  | .unary x | .convert x => checkExpr bs ctx x
  | .binary op x y =>
    match op with
    | .divUnchecked => false
    | .divVar =>
      let divOK := match y with | .varRead d => ctx.nonZero.any (· == d) | _ => false
      divOK && checkExpr bs ctx x && checkExpr bs ctx y
    | .land =>
      let ctx1 := match recognizeErrNonNil x with | some e => ctx.addNonNil e | none => ctx
      let ctx2 := match recognizeNonZero x with | some r => ctx1.addNonZero r | none => ctx1
      checkExpr bs ctx x && checkExpr bs ctx2 y
    | _ => checkExpr bs ctx x && checkExpr bs ctx y
  | .lenOf r =>
    match r.ty.kind with
    | .dict _ => true
    | k => Replay.seqKind k
  | .capOf r =>
    match r.ty.kind with
    | .channel => true
    | k => Replay.seqKind k
  | .deref p _ => p.ty.kind == .cell
  | .fieldRead r _ => !Replay.refKind r.ty.kind || r.ty.kind == .cell
  | .fieldHandle r _ role =>
    match r.ty.kind with
    | .channel => role == 0 || role == 2
    | .cell => role == 0 || role == 1 || role == 2
    | _ => false
  | .indexConst _ _ _ | .indexZero _ _ | .indexVar _ _ _ => true
  | .mapLookup m keyTag key _ => (m.ty.kind == .dict keyTag) && checkExpr bs ctx key
  | .structCons h t => checkExpr bs ctx h && checkExpr bs ctx t
  | .structLit role fields =>
    checkArgs bs ctx fields &&
    match role with
    | 0 => argsAllRole (fun r => r == 0) fields
    | 1 => argsAllRole (fun r => r == 0 || r == 1 || r == 2) fields
    | 2 => argsAllRole (fun r => r == 0 || r == 2) fields
    | _ => false
  | .sliceLit elems => checkArgs bs ctx elems && argsAllRole (fun r => r == 0) elems
  | .mapLit entries => checkArgs bs ctx entries && argsAllRole (fun r => r == 0) entries
  | .callExpr _ args _ => checkArgs bs ctx args
  | .extCallExpr bid args _ => !boundaryHasFallible bs bid && checkExtArgs bs ctx bid 0 args
  | .allocExpr args role => checkExpr bs ctx args && (role == 1 || role == 2)

def checkArgs (bs : List Boundary) (ctx : FlowCtx) : SArgs → Bool
  | .nil => true
  | .cons e _ rest => checkExpr bs ctx e && checkArgs bs ctx rest

def checkExtArgs (bs : List Boundary) (ctx : FlowCtx) (bid : Nat) (idx : Nat) : SArgs → Bool
  | .nil => true
  | .cons e _ rest =>
    let moveOK :=
      if boundaryArgMode bs bid idx == .move && exprRole e == 1 then
        checkMoveExpr e
      else
        true
    checkExpr bs ctx e && moveOK && checkExtArgs bs ctx bid (idx + 1) rest
end

def checkLVal (bs : List Boundary) (ctx : FlowCtx) : SLVal → Bool
  | .varField r _ => !Replay.refKind r.ty.kind || r.ty.kind == .cell
  | .deref p _ => p.ty.kind == .cell
  | .indexConst _ _ _ | .indexZero _ _ | .indexVar _ _ _ => true
  | .mapEntry m keyTag key _ => (m.ty.kind == .dict keyTag) && checkExpr bs ctx key

def checkRhs (bs : List Boundary) (ctx : FlowCtx) (dst : Reg) : SRhs → Bool
  | .pure e =>
    checkExpr bs ctx e &&
    if Replay.refKind dst.ty.kind then
      match e with
      | .varRead src => src.ty == dst.ty
      | .fieldHandle _ _ role
      | .structLit role _
      | .callExpr _ _ role
      | .extCallExpr _ _ role
      | .allocExpr _ role => role == kindRole dst.ty.kind
      | .sliceLit _ => dst.ty.kind == .buffer
      | .mapLit _ => match dst.ty.kind with | .dict _ => true | _ => false
      | _ => false
    else
      true
  | .allocNew => dst.ty.kind == .cell || dst.ty.kind == .channel
  | .allocMake args =>
    checkExpr bs ctx args &&
    match dst.ty.kind with
    | .buffer | .dict _ | .channel => true
    | _ => false
  | .bytesFromString e => checkExpr bs ctx e && dst.ty.kind == .buffer
  | .stringFromBytes src _ => src.ty.kind == .buffer && dst.ty.kind == .text
  | .copySlice d _ srcExpr _ =>
    d.ty.kind == .buffer && !Replay.refKind dst.ty.kind && checkExpr bs ctx srcExpr
  | .append src elems =>
    checkExpr bs ctx elems && src.ty.kind == .buffer && dst.ty == src.ty
  | .recv ch =>
    ch.ty.kind == .channel && !Replay.refKind dst.ty.kind
  | .recvMove ch =>
    ch.ty.kind == .channel && isPrivateRef dst
  | .call _ args => checkArgs bs ctx args
  | .extCall bid args => !boundaryHasFallible bs bid && checkExtArgs bs ctx bid 0 args
  | _ => false

def allNonRef (dsts : List (Option Reg)) : Bool :=
  dsts.all fun o => match o with | none => true | some r => !Replay.refKind r.ty.kind

def checkMultiRhs (bs : List Boundary) (ctx : FlowCtx) (dsts : List (Option Reg)) : SRhs → Bool
  | .call _ args => checkArgs bs ctx args
  | .extCall bid args => checkExtArgs bs ctx bid 0 args
  | .mapLookupOk m keyTag key =>
    (m.ty.kind == .dict keyTag) && checkExpr bs ctx key && allNonRef dsts
  | .recvOk ch => ch.ty.kind == .channel && allNonRef dsts
  | .recvMoveOk ch =>
    ch.ty.kind == .channel &&
    match dsts with
    | some h :: rest => isPrivateRef h && allNonRef rest
    | none :: rest => allNonRef rest
    | [] => false
  | _ => false

def checkStmtFlow (bs : List Boundary) (inLoop : Bool) (ctx : FlowCtx) : SStmt → Bool × FlowCtx
  | .nil => (true, ctx)
  | .cons h t =>
    let (ok1, c1) := checkStmtFlow bs inLoop ctx h
    let (ok2, c2) := checkStmtFlow bs inLoop c1 t
    (ok1 && ok2, c2)
  | .block body =>
    let (ok, c1) := checkStmtFlow bs inLoop ctx body
    (ok, c1)
  | .varZero dst => (!Replay.refKind dst.ty.kind, ctx.killReg dst)
  | .varInit dst rhs | .assignVar dst rhs => (checkRhs bs ctx dst rhs, ctx.killReg dst)
  | .multiAssign dsts rhs => (checkMultiRhs bs ctx dsts rhs, ctx.killRegs dsts)
  | .assignLVal lhs rhs | .compoundLVal lhs rhs =>
    (checkExpr bs ctx rhs && checkLVal bs ctx lhs, ctx)
  | .assignFieldHandle dst _ valExpr _ =>
    (dst.ty.kind == .cell && checkExpr bs ctx valExpr, ctx)
  | .compound dst rhs =>
    (!Replay.refKind dst.ty.kind && checkExpr bs ctx rhs, ctx.killReg dst)
  | .incDec dst => (!Replay.refKind dst.ty.kind && !Replay.seqKind dst.ty.kind, ctx.killReg dst)
  | .incDecLVal lhs => (checkLVal bs ctx lhs, ctx)
  | .deleteMap m keyTag key => ((m.ty.kind == .dict keyTag) && checkExpr bs ctx key, ctx)
  | .closeChan ch => (ch.ty.kind == .channel, ctx)
  | .clearCol src _ =>
    let ok := match src.ty.kind with | .buffer | .dict _ => true | _ => false
    (ok, ctx)
  | .copyStmt d _ srcExpr _ => (d.ty.kind == .buffer && checkExpr bs ctx srcExpr, ctx)
  | .callStmt _ args | .goCall _ args => (checkArgs bs ctx args, ctx)
  | .deferCall _ args => (!inLoop && checkArgs bs ctx args, ctx)
  | .deferExtCall bid args => (!inLoop && checkExtArgs bs ctx bid 0 args, ctx)
  | .extCallStmt bid args | .goExtCall bid args => (checkExtArgs bs ctx bid 0 args, ctx)
  | .send ch val => (ch.ty.kind == .channel && checkExpr bs ctx val, ctx)
  | .sendMove ch src => (ch.ty.kind == .channel && isPrivateRef src, ctx.killReg src)
  | .ret vals => (checkExpr bs ctx vals, {})
  | .retCall _ args => (checkArgs bs ctx args, {})
  | .retExtCall bid args _ => (!boundaryHasFallible bs bid && checkExtArgs bs ctx bid 0 args, {})
  | .ifElse cond thenB elseB =>
    let okCond := checkExpr bs ctx cond
    let thenCtx0 :=
      match recognizeErrNonNil cond with
      | some e => ctx.addNonNil e
      | none => ctx
    let thenCtx :=
      match recognizeNonZero cond with
      | some x => thenCtx0.addNonZero x
      | none => thenCtx0
    let elseCtx0 :=
      match recognizeErrIsNil cond with
      | some e => ctx.addNonNil e
      | none => ctx
    let elseCtx :=
      match recognizeIsZero cond with
      | some x => elseCtx0.addNonZero x
      | none => elseCtx0
    let (okT, _) := checkStmtFlow bs inLoop thenCtx thenB
    let (okE, _) := checkStmtFlow bs inLoop elseCtx elseB
    let keptNN := ctx.nonNil.filter (fun r => noWriteTo r thenB && noWriteTo r elseB)
    let keptNZ := ctx.nonZero.filter (fun r => noWriteTo r thenB && noWriteTo r elseB)
    let postCtx : FlowCtx :=
      if elseB.isNil && alwaysReturns thenB then
        let nz := match recognizeIsZero cond with | some x => x :: keptNZ | none => keptNZ
        let nn := match recognizeErrIsNil cond with | some e => e :: keptNN | none => keptNN
        { nonNil := nn, nonZero := nz }
      else
        { nonNil := keptNN, nonZero := keptNZ }
    (okCond && okT && okE, postCtx)
  | .switchStmt tag cases =>
    let okTag := match tag with | none => true | some e => checkExpr bs ctx e
    let (okC, _) := checkStmtFlow bs inLoop ctx cases
    (okTag && okC, {})
  | .caseBranch conds body next =>
    let okCond := match conds with | none => true | some e => checkExpr bs ctx e
    let (okB, _) := checkStmtFlow bs inLoop ctx body
    let (okN, _) := checkStmtFlow bs inLoop ctx next
    (okCond && okB && okN, {})
  | .whileLoop cond body =>
    let okC := match cond with | none => true | some e => checkExpr bs {} e
    let bodyCtx : FlowCtx := match cond with
      | some e => match recognizeNonZero e with | some x => { nonZero := [x] } | none => {}
      | none => {}
    let (okB, _) := checkStmtFlow bs true bodyCtx body
    (okC && okB, {})
  | .forLoop init cond post body =>
    let (okI, _) := checkStmtFlow bs inLoop ctx init
    let okC := match cond with | none => true | some e => checkExpr bs {} e
    let bodyCtx : FlowCtx := match cond with
      | some e => match recognizeNonZero e with | some x => { nonZero := [x] } | none => {}
      | none => {}
    let (okB, _) := checkStmtFlow bs true bodyCtx body
    let (okP, _) := checkStmtFlow bs false {} post
    (okI && okC && okB && okP, {})
  | .countedLoop counter base cond body =>
    let okHead := checkExpr bs {} cond && (recognizeUpper cond == some (counter, base)) && noWriteTo counter body
    let (okB, _) := checkStmtFlow bs true {} body
    (okHead && okB, {})
  | .rangeLoop src intBound k v body =>
    let isChan : Bool := match src with | some (r, _) => r.ty.kind == .channel | none => false
    let srcOK :=
      match src, intBound with
      | some (r, _), none =>
        match r.ty.kind with
        | .dict _ => true
        | .channel => v == none
        | rk => Replay.seqKind rk
      | none, some e => checkExpr bs ctx e && v == none
      | _, _ => false
    let kOK :=
      match k with
      | none => true
      | some r => if isChan then r.ty.kind != .channel else !Replay.refKind r.ty.kind
    let vOK := match v with | none => true | some r => !Replay.refKind r.ty.kind
    let (okB, _) := checkStmtFlow bs true {} body
    (srcOK && kOK && vOK && okB, {})
  | .selectStmt cases =>
    let (okC, _) := checkStmtFlow bs inLoop ctx cases
    (okC, {})
  | .selectRecv ch dst body next =>
    let chOK := ch.ty.kind == .channel
    let dstOK := match dst with | none => true | some r => r.ty.kind != .channel
    let nextCtx := match dst with | none => ctx | some r => ctx.killReg r
    let (okB, _) := checkStmtFlow bs inLoop nextCtx body
    let (okN, _) := checkStmtFlow bs inLoop ctx next
    (chOK && dstOK && okB && okN, {})
  | .selectSend ch val body next =>
    let chOK := ch.ty.kind == .channel && checkExpr bs ctx val
    let (okB, _) := checkStmtFlow bs inLoop ctx body
    let (okN, _) := checkStmtFlow bs inLoop ctx next
    (chOK && okB && okN, {})
  | .selectSendMove ch src body next =>
    let chOK := ch.ty.kind == .channel && isPrivateRef src
    let (okB, _) := checkStmtFlow bs inLoop (ctx.killReg src) body
    let (okN, _) := checkStmtFlow bs inLoop ctx next
    (chOK && okB && okN, {})
  | .selectDefault body next =>
    let (okB, _) := checkStmtFlow bs inLoop ctx body
    let (okN, _) := checkStmtFlow bs inLoop ctx next
    (okB && okN, {})
  | .breakStmt | .continueStmt => (inLoop, {})

def checkStmt (bs : List Boundary) (s : SStmt) : Bool :=
  (checkStmtFlow bs false {} s).1

def checkFunc (bs : List Boundary) (f : SFunc) : Bool :=
  (f.sig.args == f.params.map (fun p => kindRole p.ty.kind)) &&
  checkStmt bs f.body &&
  (Replay.replay (lowerFunc bs f) {}).1

-- Trust boundary contract verification (S20).
def modeMatchesRole : ArgMode → Nat → Bool
  | .data, 0 => true
  | .read, 0 => true
  | .read, 1 => true
  | .borrow, 1 => true
  | .move, 0 => true
  | .move, 1 => true
  | .channel, 2 => true
  | .shared, 2 => true
  | .callback, 3 => true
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

def retModeMatchesRole : RetMode → Nat → Bool
  | .none, _ => false
  | .data, 0 => true
  | .errVal, 0 => true
  | .freshHandle, 1 => true
  | .fallibleHandle, 1 => true
  | .freshChannel, 2 => true
  | .fallibleChannel, 2 => true
  | .freshShared, 2 => true
  | .fallibleShared, 2 => true
  | _, _ => false

def retsMatchContract (b : Boundary) (actual : List Nat) : Bool :=
  if actual.isEmpty then
    true
  else
    decide (actual.length = b.retModes.length) &&
    (List.zip b.retModes actual).all fun p =>
      (p.2 == 0) || retModeMatchesRole p.1 p.2

def boundaryEntryOK (sigs : List Replay.Signature) (b : Boundary) (s : ExtSite) : Bool :=
  (b.id == s.boundaryId) &&
  argsMatchContract b s.actualRoles &&
  retsMatchContract b s.retRoles &&
  s.callbacks.all (fun cb => sigs.any (· == cb)) &&
  (!s.spawn || (b.allowSpawn && s.actualRoles.all (fun k => k == 0 || k == 2 || k == 3)))

def checkBoundaries (sigs : List Replay.Signature) (bs : List Boundary) (sites : List ExtSite) : Bool :=
  sites.all fun s => bs.any fun b => boundaryEntryOK sigs b s

def BoundaryAllows (sigs : List Replay.Signature) (b : Boundary) (s : ExtSite) : Prop :=
  argsMatchContract b s.actualRoles = true ∧
  retsMatchContract b s.retRoles = true ∧
  (∀ cb ∈ s.callbacks, cb ∈ sigs) ∧
  (s.spawn = true → b.allowSpawn = true ∧ ∀ k ∈ s.actualRoles, k = 0 ∨ k = 2 ∨ k = 3)

def BoundarySafe (sigs : List Replay.Signature) (bs : List Boundary) (sites : List ExtSite) : Prop :=
  ∀ s ∈ sites, ∃ b ∈ bs, b.id = s.boundaryId ∧ BoundaryAllows sigs b s

theorem boundariesVerified (sigs : List Replay.Signature) (bs : List Boundary) (sites : List ExtSite)
    (h : checkBoundaries sigs bs sites = true) : BoundarySafe sigs bs sites := by
  intro s mem
  have hs := List.all_eq_true.mp h s mem
  obtain ⟨b, hb, ok⟩ := List.any_eq_true.mp hs
  simp only [boundaryEntryOK, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨b, hb, ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ?_, ?_⟩
  · intro cb hcb
    obtain ⟨x, hx, hxeq⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.1.2 cb hcb)
    rw [beq_iff_eq] at hxeq
    exact hxeq ▸ hx
  · intro yes
    have hsp := ok.2
    simp only [yes, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq] at hsp
    refine ⟨hsp.1, ?_⟩
    intro k hk
    have hcase := hsp.2 k hk
    rcases hcase with (h0 | h2) | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

-- Extraction fidelity theorems: go, defer, and move statements can never be dropped.
theorem goCall_recorded (callee : Replay.Signature) (args : SArgs) :
    callSite callee args true ∈ lowerStmtCalls (.goCall callee args) := by
  simp [lowerStmtCalls]

theorem goExtCall_recorded (bid : Nat) (args : SArgs) :
    extSite bid args [] true ∈ lowerStmtExtCalls (.goExtCall bid args) := by
  simp [lowerStmtExtCalls]

theorem deferCall_recorded (callee : Replay.Signature) (args : SArgs) :
    callSite callee args false ∈ lowerStmtCalls (.deferCall callee args) := by
  simp [lowerStmtCalls]

theorem deferExtCall_recorded (bid : Nat) (args : SArgs) :
    extSite bid args [] false ∈ lowerStmtExtCalls (.deferExtCall bid args) := by
  simp [lowerStmtExtCalls]

theorem sendMove_consumes_handle (bs : List Boundary) (ch src : Reg) :
    lowerStmt bs (.sendMove ch src) = [.atom (.move ch src)] := rfl

-- Bound method callbacks can never capture a private (Role 1) receiver.
theorem methodCallback_no_private_capture (bs : List Boundary) (ctx : FlowCtx)
    (recv : Reg) (pos : Nat) (sig : Replay.Signature)
    (h : checkExpr bs ctx (.methodCallback recv pos sig) = true) :
    kindRole recv.ty.kind = 0 ∨ kindRole recv.ty.kind = 2 := by
  simp only [checkExpr, Bool.or_eq_true, beq_iff_eq] at h
  exact h

-- Pure/shared closures can never capture a private (Role 1) variable.
theorem closureCallback_no_private_capture (bs : List Boundary) (ctx : FlowCtx)
    (captures : List (Reg × Nat)) (sig : Replay.Signature)
    (h : checkExpr bs ctx (.closureCallback captures sig) = true) :
    ∀ p ∈ captures, kindRole p.1.ty.kind = 0 ∨ kindRole p.1.ty.kind = 2 := by
  intro p hp
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.or_eq_true, beq_iff_eq] at h1
  exact h1

def checkProg (p : SProg) : Bool :=
  p.funcs.all (checkFunc p.boundaries) &&
  Replay.linked (progSigs p) (lowerCalls p) &&
  checkBoundaries (progSigs p) p.boundaries (lowerExtCalls p)

theorem frontend_sound (p : SProg) (h : checkProg p = true) :
    (∀ f ∈ p.funcs, Replay.Safe (lowerFunc p.boundaries f)) ∧
    Replay.Closed (progSigs p) (lowerCalls p) ∧
    BoundarySafe (progSigs p) p.boundaries (lowerExtCalls p) := by
  simp only [checkProg, Bool.and_eq_true] at h
  refine ⟨?_, Replay.linkage _ _ h.1.2, boundariesVerified _ _ _ h.2⟩
  intro f mem
  have hf := List.all_eq_true.mp h.1.1 f mem
  simp only [checkFunc, Bool.and_eq_true] at hf
  intro h_heap c s log exec
  exact Replay.certified (lowerFunc p.boundaries f) hf.2 exec

theorem goCall_no_private_escape (p : SProg) (h : checkProg p = true)
    {s : Replay.Site} (hs : s ∈ lowerCalls p) (hspawn : s.spawn = true) :
    s.callee.returns = false ∧ ∀ k ∈ s.actual, k = 0 ∨ k = 2 := by
  have closed := (frontend_sound p h).2.1
  exact (closed s hs).2.2 hspawn

theorem goExtCall_no_private_escape (p : SProg) (h : checkProg p = true)
    {s : ExtSite} (hs : s ∈ lowerExtCalls p) (hspawn : s.spawn = true) :
    ∃ b ∈ p.boundaries, b.id = s.boundaryId ∧ b.allowSpawn = true ∧
      ∀ k ∈ s.actualRoles, k = 0 ∨ k = 2 ∨ k = 3 := by
  have bsafe := (frontend_sound p h).2.2
  obtain ⟨b, hb, hid, hallows⟩ := bsafe s hs
  obtain ⟨hsp, hroles⟩ := hallows.2.2.2 hspawn
  exact ⟨b, hb, hid, hsp, hroles⟩

theorem callbacks_verified (p : SProg) (h : checkProg p = true)
    {s : ExtSite} (hs : s ∈ lowerExtCalls p) {cb : Replay.Signature} (hcb : cb ∈ s.callbacks) :
    ∃ f ∈ p.funcs, f.sig = cb ∧ Replay.Safe (lowerFunc p.boundaries f) := by
  obtain ⟨hsafe, _, hbsafe⟩ := frontend_sound p h
  obtain ⟨_, _, _, hallows⟩ := hbsafe s hs
  have hmem := hallows.2.2.1 cb hcb
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp hmem
  exact ⟨f, hf, hsig, hsafe f hf⟩

def validateFrontend (p : SProg) (plans : List Replay.Plan)
    (calls : List Replay.Site) (exts : List ExtSite) : Bool :=
  checkProg p &&
  (plans == p.funcs.map (lowerFunc p.boundaries)) &&
  (calls == lowerCalls p) &&
  (exts == lowerExtCalls p)

theorem translation_valid (p : SProg) (plans : List Replay.Plan)
    (calls : List Replay.Site) (exts : List ExtSite)
    (h : validateFrontend p plans calls exts = true) :
    (∀ pl ∈ plans, Replay.Safe pl) ∧
    Replay.Closed (progSigs p) calls ∧
    BoundarySafe (progSigs p) p.boundaries exts ∧
    plans = p.funcs.map (lowerFunc p.boundaries) ∧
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

-- Modular per-function frontend verification for parallel sharded proofs and caching.
def validateFunc (sigs : List Replay.Signature) (bs : List Boundary) (f : SFunc)
    (plan : Replay.Plan) (calls : List Replay.Site) (exts : List ExtSite) : Bool :=
  sigs.any (· == f.sig) &&
  checkFunc bs f &&
  Replay.linked sigs (lowerStmtCalls f.body) &&
  checkBoundaries sigs bs (lowerStmtExtCalls f.body) &&
  (plan == lowerFunc bs f) &&
  (calls == lowerStmtCalls f.body) &&
  (exts == lowerStmtExtCalls f.body)

theorem func_translation_valid (sigs : List Replay.Signature) (bs : List Boundary) (f : SFunc)
    (plan : Replay.Plan) (calls : List Replay.Site) (exts : List ExtSite)
    (h : validateFunc sigs bs f plan calls exts = true) :
    f.sig ∈ sigs ∧
    Replay.Safe plan ∧
    Replay.Closed sigs calls ∧
    BoundarySafe sigs bs exts ∧
    plan = lowerFunc bs f ∧
    calls = lowerStmtCalls f.body ∧
    exts = lowerStmtExtCalls f.body := by
  simp only [validateFunc, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hmem, hfunc⟩, hlink⟩, hbound⟩, hplan⟩, hcalls⟩, hexts⟩ := h
  obtain ⟨x, hx, hxeq⟩ := List.any_eq_true.mp hmem
  rw [beq_iff_eq] at hxeq
  subst hxeq
  simp only [checkFunc, Bool.and_eq_true] at hfunc
  refine ⟨hx, ?_, hcalls ▸ Replay.linkage _ _ hlink, hexts ▸ boundariesVerified _ _ _ hbound,
    hplan, hcalls, hexts⟩
  rw [hplan]
  exact Replay.certified (lowerFunc bs f) hfunc.2

end Golemm.Frontend
