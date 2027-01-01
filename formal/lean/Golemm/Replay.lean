import Golemm.Control

namespace Golemm.Replay

-- Finite representations of Flow. A join may forget facts, never add them.
structure Env where
  vars : List Reg := []
  bounds : List (Reg × Reg) := []
  low : List Reg := []
  room : List Reg := []
  unique : List Reg := []

def Env.flow (f : Env) : Flow :=
  ⟨fun k => k ∈ f.vars, fun i a => (i, a) ∈ f.bounds,
   fun i => i ∈ f.low, fun i => i ∈ f.room, fun k => k ∈ f.unique⟩

def Env.clear (f : Env) : Env := { f with bounds := [] }

def Env.clearLoop (f : Env) : Env := { f with bounds := [], unique := [] }

def Env.bind (f : Env) (k : Reg) (counter : Bool := false) (uniq : Bool := false) : Env where
  vars := k :: f.vars
  bounds := f.bounds.filter fun p => p.1 != k && p.2 != k
  low := if counter then k :: f.low else f.low.filter (· != k)
  room := f.room.filter (· != k)
  unique := if uniq then k :: f.unique else f.unique.filter (· != k)

def Env.unalias (f : Env) (x : Reg) : Env :=
  { f with unique := f.unique.filter (· != x) }

def Env.kill (f : Env) (k : Reg) : Env where
  vars := f.vars.filter (· != k)
  bounds := f.bounds.filter fun p => p.1 != k && p.2 != k
  low := f.low.filter (· != k)
  room := f.room.filter (· != k)
  unique := f.unique.filter (· != k)

def Env.learn (f : Env) (i a : Reg) (counted : Bool) : Env :=
  { f with bounds := (i, a) :: f.bounds, room := if counted then i :: f.room else f.room }

def Env.joinBranch (f l r : Env) : Env where
  vars := f.vars.filter fun k => l.vars.any (· == k) && r.vars.any (· == k)
  bounds := []
  low := f.low.filter fun k => l.low.any (· == k) && r.low.any (· == k)
  room := f.room.filter fun k => l.room.any (· == k) && r.room.any (· == k)
  unique := f.unique.filter fun k => l.unique.any (· == k) && r.unique.any (· == k)

def Env.covers (f g : Env) : Bool :=
  g.vars.all (fun k => f.vars.any (· == k)) &&
  g.bounds.all (fun p => f.bounds.any (· == p)) &&
  g.low.all (fun k => f.low.any (· == k)) &&
  g.room.all (fun k => f.room.any (· == k)) &&
  g.unique.all (fun k => f.unique.any (· == k))

private theorem mem_of_any_beq {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α}
    (h : xs.any (· == x) = true) : x ∈ xs := by
  obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp h
  rw [beq_iff_eq] at heq
  exact heq ▸ hy

theorem Env.covered {f g : Env} (p : f.covers g = true) : f.flow.Weakens g.flow := by
  simp only [covers, Bool.and_eq_true, List.all_eq_true] at p
  exact ⟨fun k hk => mem_of_any_beq (p.1.1.1.1 k hk),
         fun i a h => mem_of_any_beq (p.1.1.1.2 (i, a) h),
         fun k hk => mem_of_any_beq (p.1.1.2 k hk),
         fun k hk => mem_of_any_beq (p.1.2 k hk),
         fun k hk => mem_of_any_beq (p.2 k hk)⟩

theorem Env.forget (f : Env) : f.flow.Weakens f.clear.flow :=
  ⟨fun _ => id, fun _ _ p => by simp [flow, clear] at p, fun _ => id, fun _ => id, fun _ => id⟩

theorem Env.forgetLoop (f : Env) : f.flow.Weakens f.clearLoop.flow :=
  ⟨fun _ => id, fun _ _ p => by simp [flow, clearLoop] at p,
   fun _ => id, fun _ => id, fun _ p => by simp [flow, clearLoop] at p⟩

theorem Env.joinBranch_left (f l r : Env) : l.flow.Weakens (Env.joinBranch f l r).flow := by
  refine ⟨?_, fun _ _ p => by simp [flow, joinBranch] at p, ?_, ?_, ?_⟩
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.1
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.1
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.1
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.1

theorem Env.joinBranch_right (f l r : Env) : r.flow.Weakens (Env.joinBranch f l r).flow := by
  refine ⟨?_, fun _ _ p => by simp [flow, joinBranch] at p, ?_, ?_, ?_⟩
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.2
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.2
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.2
  · intro k hk
    simp only [flow, joinBranch, List.mem_filter, Bool.and_eq_true] at hk
    exact mem_of_any_beq hk.2.2

theorem Env.bound (f : Env) (k : Reg) (b u : Bool) {up : Prop} (hu : u = true → up) :
    (f.flow.put k True (if b then True else False) up).Weakens (f.bind k b u).flow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j h
    by_cases e : j = k <;> simp [Flow.put, flow, bind, e] at h ⊢
    exact h
  · intro i a h
    simp [flow, bind] at h
    exact ⟨h.2.1, h.2.2, h.1⟩
  · intro j h
    cases b <;> by_cases e : j = k <;> simp [Flow.put, flow, bind, e] at h ⊢ <;> assumption
  · intro j h
    simp [flow, bind] at h
    exact ⟨h.2, h.1⟩
  · intro j h
    cases u with
    | false =>
      by_cases e : j = k <;> simp [Flow.put, flow, bind, e] at h ⊢
      exact h
    | true =>
      by_cases e : j = k
      · subst j; simp [Flow.put]; exact hu rfl
      · simp [Flow.put, flow, bind, e] at h ⊢
        exact h

theorem Env.unaliased (f : Env) (x : Reg) :
    (f.flow.unalias x).Weakens (f.unalias x).flow := by
  refine ⟨fun _ => id, fun _ _ => id, fun _ => id, fun _ => id, ?_⟩
  intro k h
  simp [flow, Env.unalias] at h
  exact ⟨h.2, h.1⟩

theorem Env.killed (f : Env) (k : Reg) :
    (f.flow.put k False False False).Weakens (f.kill k).flow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j h
    simp [flow, kill] at h
    simp [Flow.put, flow, h.2, h.1]
  · intro i a h
    simp [flow, kill] at h
    exact ⟨h.2.1, h.2.2, h.1⟩
  · intro j h
    simp [flow, kill] at h
    simp [Flow.put, flow, h.2, h.1]
  · intro j h
    simp [flow, kill] at h
    exact ⟨h.2, h.1⟩
  · intro j h
    simp [flow, kill] at h
    simp [Flow.put, flow, h.2, h.1]

theorem Env.learned (f : Env) (i a : Reg) (b : Bool) :
    (f.flow.learn i a).Weakens (f.learn i a b).flow := by
  refine ⟨fun _ => id, ?_, fun _ => id, ?_, fun _ => id⟩
  · intro j k h
    simpa [Env.learn, Flow.learn, flow] using h
  · intro j h
    cases b
    · exact Or.inr h
    · simpa [Env.learn, Flow.learn, flow] using h

def seqKind : Kind → Bool
  | .text | .array _ | .buffer => true
  | _ => false

def refKind : Kind → Bool
  | .channel | .dict _ | .cell | .buffer => true
  | _ => false

def canIndex (f : Env) (i a : Reg) : Bool :=
  f.vars.any (· == i) && f.vars.any (· == a) && (i.ty.kind == .integer) &&
    (i.thread == a.thread) && seqKind a.ty.kind

theorem indexOK {f : Env} {i a : Reg} (h : canIndex f i a = true) : usable f.flow i a := by
  simp only [canIndex, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨mem_of_any_beq h.1.1.1.1, mem_of_any_beq h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  have c := h.2
  cases e : a.ty.kind <;> simp [e, seqKind, sequence] at c ⊢

def modeOK (f : Env) (u : Use) : Bool :=
  let a := u.base
  match u.mode with
  | .direct => (a.ty.kind == .cell) || (a.ty.kind == .local) ||
       ((a.ty.kind == .integer) && !u.write)
  | .index i => canIndex f i a && f.bounds.any (· == (i, a))
  | .constant j => match a.ty.kind with
    | .array n => decide (j < n)
    | _ => false
  | .lookup key => a.ty.kind == .dict key
  | .sync => (a.ty.kind == .channel) && u.path.isEmpty

def useOK (f : Env) (u : Use) : Bool :=
  f.vars.any (· == u.base) &&
  (selectField u.base.ty.elem u.path == some u.target) &&
  (!(u.base.ty.kind == .text) || !u.write) && modeOK f u

theorem checkedUse {f : Env} {u : Use} (h : useOK f u = true) : allowed f.flow u := by
  simp only [useOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne] at h
  refine ⟨mem_of_any_beq h.1.1.1, h.1.1.2, ?_, ?_⟩
  · intro ht
    rcases h.1.2 with ne | wf
    · exact (ne ht).elim
    · exact wf
  · have m := h.2
    cases e : u.mode <;> simp only [modeOK, e, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at m ⊢
    · rcases m with (hc | hl) | ⟨hi, wf⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl hl)
      · exact Or.inr (Or.inr ⟨hi, wf⟩)
    · exact ⟨indexOK m.1, mem_of_any_beq m.2⟩
    · cases eq : u.base.ty.kind <;> simp [eq] at m ⊢
      exact m
    · exact m
    · exact m

def bufOK (f : Env) (x y : Reg) : Bool :=
  f.vars.any (· == x) && (x.ty.kind == .buffer) && (y.ty == x.ty) && (y.thread == x.thread)

def enabled (f : Env) : Op → Bool
  | .alias x y => f.vars.any (· == x) && (y.ty == x.ty) &&
      ((y.thread == x.thread) || (x.ty.kind == .channel)) && refKind x.ty.kind
  | .borrow x => f.vars.any (· == x) && refKind x.ty.kind
  | .move ch x => f.vars.any (· == ch) && (ch.ty.kind == .channel) &&
      f.vars.any (· == x) && f.unique.any (· == x) &&
      refKind x.ty.kind && !(x.ty.kind == .channel)
  | .transferOut x => f.vars.any (· == x) && f.unique.any (· == x) &&
      refKind x.ty.kind && !(x.ty.kind == .channel)
  | .recvMove ch dst => f.vars.any (· == ch) && (ch.ty.kind == .channel) &&
      refKind dst.ty.kind && !(dst.ty.kind == .channel)
  | .guard i a => canIndex f i a
  | .test i a => canIndex f i a && f.low.any (· == i)
  | .zero i => f.vars.any (· == i) && (i.ty.kind == .integer)
  | .inc i => f.vars.any (· == i) && (i.ty.kind == .integer) &&
      f.low.any (· == i) && f.room.any (· == i)
  | .use u => useOK f u
  | .push x y | .grow x y => bufOK f x y
  | .drop _ | .collect _ => false
  | .fresh _ | .skip => true

private theorem refKind_shareable {k : Kind} (h : refKind k = true) : shareable k := by
  cases k <;> simp [refKind, shareable] at h ⊢

theorem checked {f : Env} {op : Op} (h : enabled f op = true) : check f.flow op := by
  cases op <;> simp only [enabled, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    bufOK, beq_iff_eq, beq_eq_false_iff_ne] at h
  case alias x y =>
    exact ⟨mem_of_any_beq h.1.1.1, h.1.1.2, refKind_shareable h.2, h.1.2⟩
  case borrow x =>
    exact ⟨mem_of_any_beq h.1, refKind_shareable h.2⟩
  case move ch x =>
    exact ⟨mem_of_any_beq h.1.1.1.1.1, h.1.1.1.1.2, mem_of_any_beq h.1.1.1.2,
      mem_of_any_beq h.1.1.2, refKind_shareable h.1.2, h.2⟩
  case transferOut x =>
    exact ⟨mem_of_any_beq h.1.1.1, mem_of_any_beq h.1.1.2, refKind_shareable h.1.2, h.2⟩
  case recvMove ch dst =>
    exact ⟨mem_of_any_beq h.1.1.1, h.1.1.2, refKind_shareable h.1.2, h.2⟩
  case guard => exact indexOK h
  case test => exact ⟨indexOK h.1, mem_of_any_beq h.2⟩
  case zero => exact ⟨mem_of_any_beq h.1, h.2⟩
  case inc =>
    exact ⟨mem_of_any_beq h.1.1.1, h.1.1.2, mem_of_any_beq h.1.2, mem_of_any_beq h.2⟩
  case use => exact checkedUse h
  case push => exact ⟨mem_of_any_beq h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  case grow => exact ⟨mem_of_any_beq h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  all_goals first | trivial | contradiction

def update (f : Env) : Op → Env
  | .fresh k => f.bind k false (k.ty.kind != .channel)
  | .alias x y => (f.unalias x).bind y false false
  | .borrow _ => f
  | .move _ x | .transferOut x => f.kill x
  | .recvMove _ dst => f.bind dst false (dst.ty.kind != .channel)
  | .guard i a => f.learn i a false
  | .test i a => f.learn i a true
  | .zero i | .inc i => f.bind i true false
  | .push x y =>
      if x == y then f.bind y false (f.unique.any (· == x))
      else (f.unalias x).bind y false false
  | .grow _ y => f.bind y false (y.ty.kind != .channel)
  | _ => f

def updateAppend (f : Env) (x y : Reg) : Env :=
  if x == y then f.bind y false (f.unique.any (· == x))
  else (f.unalias x).bind y false false

theorem updated {f : Env} {op : Op} (h : enabled f op = true) :
    (after f.flow op).Weakens (update f op).flow := by
  cases op with
  | fresh k =>
    exact f.bound k false (k.ty.kind != .channel) (by simp)
  | alias x y =>
    have hw := weakenPut (f.unaliased x) y True False False
    exact hw.trans ((f.unalias x).bound y false false (by simp))
  | borrow _ | use _ | skip => exact reflFlow _
  | move _ x | transferOut x => exact f.killed x
  | recvMove _ dst =>
    exact f.bound dst false (dst.ty.kind != .channel) (by simp)
  | guard i a => exact f.learned i a false
  | test i a => exact f.learned i a true
  | zero i | inc i => exact f.bound i true false (by simp)
  | push x y =>
    dsimp [after, update]
    by_cases hxy : x = y
    · subst hxy
      simp only [beq_self_eq_true, ↓reduceIte]
      exact f.bound x false (f.unique.any (· == x)) (fun hu => mem_of_any_beq hu)
    · have hne : (x == y) = false := beq_false_of_ne hxy
      simp only [hxy, ↓reduceIte, hne, Bool.false_eq_true]
      have hw := weakenPut (f.unaliased x) y True False False
      exact hw.trans ((f.unalias x).bound y false false (by simp))
  | grow _ y =>
    exact f.bound y false (y.ty.kind != .channel) (by simp)
  | drop _ | collect _ => simp [enabled] at h

theorem updatedAppendPush {f : Env} {x y : Reg} (h : bufOK f x y = true) :
    (after f.flow (.push x y)).Weakens (updateAppend f x y).flow :=
  updated (op := .push x y) h

theorem updatedAppendGrow {f : Env} {x y : Reg} (h : bufOK f x y = true) :
    (after f.flow (.grow x y)).Weakens (updateAppend f x y).flow := by
  have hy : y.ty.kind ≠ .channel := by
    simp only [bufOK, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.2, h.1.1.2]
    decide
  dsimp [after, updateAppend]
  by_cases hxy : x = y
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte]
    exact f.bound x false (f.unique.any (· == x)) (fun _ => hy)
  · have hne : (x == y) = false := beq_false_of_ne hxy
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hbase : f.flow.Weakens (f.flow.unalias x) :=
      ⟨fun _ => id, fun _ _ => id, fun _ => id, fun _ => id, fun _ p => p.2⟩
    have hw : (f.flow.put y True False (y.ty.kind ≠ .channel)).Weakens
        ((f.flow.unalias x).put y True False False) :=
      weakenPutImp hbase y id id False.elim
    have hw2 := weakenPut (f.unaliased x) y True False False
    exact (hw.trans hw2).trans ((f.unalias x).bound y false false (by simp))

end Golemm.Replay

namespace Golemm.Replay

inductive Plan where
  | done
  | clear
  | atom (op : Op)
  | append (x y : Reg)
  | seq (a b : Plan)
  | choice (a b : Plan)
  | loop (a : Plan)
  deriving DecidableEq, Repr

def Plan.access (x : Reg) (m : Mode) (path : Path) (write : Bool) : Plan :=
  .atom (.use ⟨x, m, path, (selectField x.ty.elem path).getD (.atom 0), write⟩)

def code : Plan → Code
  | .done | .clear => .done
  | .atom op => .atom op
  | .append x y => .choice (.atom (.push x y)) (.atom (.grow x y))
  | .seq a b => .seq (code a) (code b)
  | .choice a b => .choice (code a) (code b)
  | .loop a => .repeatBody (code a)

def replay : Plan → Env → Bool × Env
  | .done, f => (true, f)
  | .clear, f => (true, f.clear)
  | .atom op, f => (enabled f op, update f op)
  | .append x y, f => (bufOK f x y, updateAppend f x y)
  | .seq a b, f =>
    let l := replay a f
    let r := replay b l.2
    (l.1 && r.1, r.2)
  | .choice a b, f =>
    let l := replay a f
    let r := replay b f
    (l.1 && r.1, Env.joinBranch f l.2 r.2)
  | .loop a, f =>
    let l := replay a f.clearLoop
    (l.1 && l.2.covers f.clearLoop, f.clearLoop)

def allRegs : Region := fun _ => True
def library : Functions := fun _ => ⟨allRegs, empty, empty, .done⟩

theorem actions (f : Env) (op : Op) (h : enabled f op = true) :
    Typed library allRegs f.flow (.atom op) (update f op).flow := by
  apply Typed.weaken (reflFlow _) _ (updated h)
  exact .atom (by cases op <;> simp [Writes, allRegs]) (checked h)

theorem replayTyped (p : Plan) (f : Env) (ok : (replay p f).1 = true) :
    Typed library allRegs f.flow (code p) (replay p f).2.flow := by
  induction p generalizing f with
  | done => exact .done
  | clear => exact .weaken f.forget .done (reflFlow _)
  | atom op => exact actions f op ok
  | append x y =>
    refine .choice ?_ ?_
    · exact .weaken (reflFlow _) (.atom ⟨trivial, trivial⟩ (checked (op := .push x y) ok))
        (updatedAppendPush ok)
    · exact .weaken (reflFlow _) (.atom trivial (checked (op := .grow x y) ok))
        (updatedAppendGrow ok)
  | seq a b l r =>
    simp only [replay, Bool.and_eq_true] at ok
    exact .seq (l f ok.1) (r _ ok.2)
  | choice a b l r =>
    simp only [replay, Bool.and_eq_true] at ok
    exact .choice
      (.weaken (reflFlow _) (l f ok.1) (Env.joinBranch_left f _ _))
      (.weaken (reflFlow _) (r f ok.2) (Env.joinBranch_right f _ _))
  | loop a ih =>
    simp only [replay, Bool.and_eq_true] at ok
    exact .weaken f.forgetLoop (.loop (.weaken (reflFlow _) (ih _ ok.1)
      (Env.covered ok.2))) (reflFlow _)

def Safe (p : Plan) : Prop :=
  ∀ {h c s log}, Execution library h (code p) c s log → Six h log

theorem certified (p : Plan) (ok : (replay p {}).1 = true) : Safe p := by
  have init : ({} : Env).flow = empty := by
    simp [Env.flow, empty]
  have typed := replayTyped p {} ok
  rw [init] at typed
  intro h c s log execution
  exact (soundness (fun _ => .done) typed execution).1

end Golemm.Replay

namespace Golemm.Replay

structure Signature where
  name : Nat
  args : List Nat
  returns : Bool
  deriving DecidableEq, Repr

structure Site where
  callee : Signature
  actual : List Nat
  spawn : Bool
  deriving DecidableEq, Repr

-- Roles: 0 is data, 1 private, 2 channel. Check the complete list,
-- including edges into functions that are unreachable from main.
def linked (decls : List Signature) (calls : List Site) : Bool :=
  calls.all fun s => decls.any (· == s.callee) &&
    (s.actual == s.callee.args) &&
    (!s.spawn || (!s.callee.returns && s.actual.all fun k => k == 0 || k == 2))

def Closed (decls : List Signature) (calls : List Site) : Prop :=
  ∀ s ∈ calls, s.callee ∈ decls ∧ s.actual = s.callee.args ∧
    (s.spawn = true → s.callee.returns = false ∧ ∀ k ∈ s.actual, k = 0 ∨ k = 2)

theorem linkage (decls : List Signature) (calls : List Site)
    (h : linked decls calls = true) : Closed decls calls := by
  intro s mem
  have entry := List.all_eq_true.mp h s mem
  simp only [Bool.and_eq_true, beq_iff_eq] at entry
  refine ⟨mem_of_any_beq entry.1.1, entry.1.2, ?_⟩
  intro yes
  simpa [yes, List.all_eq_true] using entry.2

end Golemm.Replay
