import Golemm.Control

namespace Golemm.Replay

-- Finite representations of Flow. A join may forget facts, never add them.
structure Env where
  vars : List Reg := []
  bounds : List (Reg × Reg) := []
  low : List Reg := []
  room : List Reg := []

def Env.flow (f : Env) : Flow :=
  ⟨fun k => k ∈ f.vars, fun i a => (i,a) ∈ f.bounds,
   fun i => i ∈ f.low, fun i => i ∈ f.room⟩

def Env.clear (f : Env) : Env := {f with bounds := []}

def Env.bind (f : Env) (k : Reg) (counter : Bool := false) : Env where
  vars := k :: f.vars
  bounds := f.bounds.filter fun p => p.1 != k && p.2 != k
  low := if counter then k :: f.low else f.low.filter (· != k)
  room := f.room.filter (· != k)

def Env.learn (f : Env) (i a : Reg) (counted : Bool) : Env :=
  {f with bounds := (i,a)::f.bounds, room := if counted then i::f.room else f.room}

def Env.covers (f g : Env) : Bool :=
  g.vars.all (fun k => decide (k ∈ f.vars)) &&
  g.bounds.all (fun p => decide (p ∈ f.bounds)) &&
  g.low.all (fun k => decide (k ∈ f.low)) &&
  g.room.all (fun k => decide (k ∈ f.room))

theorem Env.covered {f g : Env} (p : f.covers g = true) : f.flow.Weakens g.flow := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at p
  exact ⟨p.1.1.1,fun i a => p.1.1.2 (i,a),p.1.2,p.2⟩

theorem Env.forget (f : Env) : f.flow.Weakens f.clear.flow :=
  ⟨fun _ => id,fun _ _ p => by simp [flow,clear] at p,fun _ => id,fun _ => id⟩

theorem Env.bound (f : Env) (k : Reg) (b : Bool) :
    (f.flow.put k True (if b then True else False)).Weakens (f.bind k b).flow := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j h
    by_cases e : j = k <;> simp [Flow.put,flow,bind,e] at h ⊢
    exact h
  · intro i a h
    simp [flow,bind] at h
    exact ⟨h.2.1,h.2.2,h.1⟩
  · intro j h
    cases b <;> by_cases e : j = k <;> simp [Flow.put,flow,bind,e] at h ⊢ <;> assumption
  · intro j h
    simp [flow,bind] at h
    exact ⟨h.2,h.1⟩

theorem Env.learned (f : Env) (i a : Reg) (b : Bool) :
    (f.flow.learn i a).Weakens (f.learn i a b).flow := by
  refine ⟨fun _ => id,?_,fun _ => id,?_⟩
  · intro j k h
    simpa [Env.learn,Flow.learn,flow] using h
  · intro j h
    cases b
    · exact Or.inr h
    · simpa [Env.learn,Flow.learn,flow] using h

def seqKind : Kind → Bool
  | .text | .array _ | .buffer => true
  | _ => false

def refKind : Kind → Bool
  | .channel | .dict _ | .cell | .buffer => true
  | _ => false

def canIndex (f : Env) (i a : Reg) : Bool :=
  decide (i ∈ f.vars) && decide (a ∈ f.vars) && decide (i.ty.kind = .integer) &&
    decide (i.thread = a.thread) && seqKind a.ty.kind

theorem indexOK {f : Env} {i a : Reg} (h : canIndex f i a = true) : usable f.flow i a := by
  simp [canIndex] at h
  refine ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,?_⟩
  have c := h.2
  cases e : a.ty.kind <;> simp [e,seqKind,sequence] at c ⊢

def modeOK (f : Env) (u : Use) : Bool :=
  let a := u.base
  match u.mode with
  | .direct => decide (a.ty.kind = .cell ∨ a.ty.kind = .local ∨
       (a.ty.kind = .integer ∧ u.write = false))
  | .index i => canIndex f i a && decide ((i,a) ∈ f.bounds)
  | .constant j => match a.ty.kind with
    | .array n => decide (j < n)
    | _ => false
  | .lookup key => decide (a.ty.kind = .dict key)
  | .sync => decide (a.ty.kind = .channel ∧ u.path = [])

def useOK (f : Env) (u : Use) : Bool :=
  decide (u.base ∈ f.vars) &&
  decide (selectField u.base.ty.elem u.path = some u.target) &&
  decide (u.base.ty.kind = .text → u.write = false) && modeOK f u

theorem checkedUse {f : Env} {u : Use} (h : useOK f u = true) : allowed f.flow u := by
  simp only [useOK,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,?_⟩
  have m := h.2
  cases e : u.mode <;> simp only [modeOK,e,Bool.and_eq_true,decide_eq_true_eq] at m ⊢
  · exact m
  · exact ⟨indexOK m.1,m.2⟩
  · cases eq : u.base.ty.kind <;> simp [eq] at m ⊢
    exact m
  · exact m
  · exact m

def bufOK (f : Env) (x y : Reg) : Bool :=
  decide (x ∈ f.vars ∧ x.ty.kind = .buffer ∧ y.ty = x.ty ∧ y.thread = x.thread)

def enabled (f : Env) : Op → Bool
  | .alias x y => decide (x ∈ f.vars ∧ y.ty = x.ty ∧
      (y.thread = x.thread ∨ x.ty.kind = .channel)) && refKind x.ty.kind
  | .guard i a => canIndex f i a
  | .test i a => canIndex f i a && decide (i ∈ f.low)
  | .zero i => decide (i ∈ f.vars ∧ i.ty.kind = .integer)
  | .inc i => decide (i ∈ f.vars ∧ i.ty.kind = .integer ∧ i ∈ f.low ∧ i ∈ f.room)
  | .use u => useOK f u
  | .push x y | .grow x y => bufOK f x y
  | .drop _ | .collect _ => false
  | .fresh _ | .skip => true

theorem checked {f : Env} {op : Op} (h : enabled f op = true) : check f.flow op := by
  cases op <;> simp only [enabled,Bool.and_eq_true,bufOK,decide_eq_true_eq] at h
  case alias x y =>
    refine ⟨h.1.1,h.1.2.1,?_,h.1.2.2⟩
    have ok := h.2
    cases e : x.ty.kind <;> simp [e,refKind,shareable] at ok ⊢
  case guard => exact indexOK h
  case test => exact ⟨indexOK h.1,h.2⟩
  case use => exact checkedUse h
  all_goals first | exact h | trivial | contradiction

def update (f : Env) : Op → Env
  | .fresh k | .alias _ k | .push _ k | .grow _ k => f.bind k
  | .guard i a => f.learn i a false
  | .test i a => f.learn i a true
  | .zero i | .inc i => f.bind i true
  | _ => f

theorem updated {f : Env} {op : Op} (h : enabled f op = true) :
    (after f.flow op).Weakens (update f op).flow := by
  cases op <;> first
    | exact reflFlow _
    | exact f.learned _ _ true
    | exact f.learned _ _ false
    | exact f.bound _ true
    | exact f.bound _ false
    | simp [enabled] at h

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
  .atom (.use ⟨x,m,path,(selectField x.ty.elem path).getD (.atom 0),write⟩)

def code : Plan → Code
  | .done | .clear => .done
  | .atom op => .atom op
  | .append x y => .choice (.atom (.push x y)) (.atom (.grow x y))
  | .seq a b => .seq (code a) (code b)
  | .choice a b => .choice (code a) (code b)
  | .loop a => .repeatBody (code a)

def replay : Plan → Env → Bool × Env
  | .done, f => (true,f)
  | .clear, f => (true,f.clear)
  | .atom op, f => (enabled f op,update f op)
  | .append x y, f => (bufOK f x y,f.bind y)
  | .seq a b, f =>
    let l := replay a f
    let r := replay b l.2
    (l.1 && r.1,r.2)
  | .choice a b, f =>
    let l := replay a f
    let r := replay b f
    (l.1 && r.1 && l.2.covers f.clear && r.2.covers f.clear, f.clear)
  | .loop a, f =>
    let l := replay a f.clear
    (l.1 && l.2.covers f.clear, f.clear)

def allRegs : Region := fun _ => True
def library : Functions := fun _ => ⟨allRegs,empty,empty,.done⟩

theorem actions (f : Env) (op : Op) (h : enabled f op = true) :
    Typed library allRegs f.flow (.atom op) (update f op).flow := by
  apply Typed.weaken (reflFlow _) _ (updated h)
  exact .atom (by cases op <;> simp [Writes,allRegs]) (checked h)

theorem replayTyped (p : Plan) (f : Env) (ok : (replay p f).1 = true) :
    Typed library allRegs f.flow (code p) (replay p f).2.flow := by
  induction p generalizing f with
  | done => exact .done
  | clear => exact .weaken f.forget .done (reflFlow _)
  | atom op => exact actions f op ok
  | append x y => exact .choice (actions f (.push x y) ok) (actions f (.grow x y) ok)
  | seq a b l r =>
    simp only [replay,Bool.and_eq_true] at ok
    exact .seq (l f ok.1) (r _ ok.2)
  | choice a b l r =>
    simp only [replay,Bool.and_eq_true] at ok
    exact .choice (.weaken (reflFlow _) (l f ok.1.1.1) (Env.covered ok.1.2))
      (.weaken (reflFlow _) (r f ok.1.1.2) (Env.covered ok.2))
  | loop a ih =>
    simp only [replay,Bool.and_eq_true] at ok
    exact .weaken f.forget (.loop (.weaken (reflFlow _) (ih _ ok.1)
      (Env.covered ok.2))) (reflFlow _)

def Safe (p : Plan) : Prop :=
  ∀ {h c s log}, Execution library h (code p) c s log → Six h log

theorem certified (p : Plan) (ok : (replay p {}).1 = true) : Safe p := by
  have init : ({} : Env).flow = empty := by
    simp [Env.flow,empty]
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
  calls.all fun s => decide (s.callee ∈ decls) &&
    decide (s.actual = s.callee.args) &&
    (!s.spawn || (!s.callee.returns && s.actual.all fun k => k == 0 || k == 2))

def Closed (decls : List Signature) (calls : List Site) : Prop :=
  ∀ s ∈ calls, s.callee ∈ decls ∧ s.actual = s.callee.args ∧
    (s.spawn = true → s.callee.returns = false ∧ ∀ k ∈ s.actual, k = 0 ∨ k = 2)

theorem linkage (decls : List Signature) (calls : List Site)
    (h : linked decls calls = true) : Closed decls calls := by
  intro s mem
  have entry := List.all_eq_true.mp h s mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at entry
  refine ⟨entry.1.1,entry.1.2,?_⟩
  intro yes
  simpa [yes,List.all_eq_true] using entry.2

end Golemm.Replay
