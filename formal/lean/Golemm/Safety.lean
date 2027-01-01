import Golemm.Trace

namespace Golemm

structure Program (Node : Type) where
  entry : Node
  edge : Node → Op → Node → Prop

structure Accepted {Node : Type} (P : Program Node) (flow : Node → Flow) : Prop where
  start : flow P.entry = empty
  guarded : ∀ p op q, P.edge p op q → check (flow p) op
  follow : ∀ p op q, P.edge p op q → (after (flow p) op).Weakens (flow q)

inductive Run {Node : Type} (P : Program Node) (h : Heap) :
    Node → State → List Frame → Prop where
  | start : Run P h P.entry initial []
  | snoc {p s log op q t} : Run P h p s log → P.edge p op q → Step h s op t →
      Run P h q t (⟨s, op, t⟩ :: log)

def NoNil (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ a, Hits e a → 0 < a.obj

def NoUAF (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ a, Hits e a →
    e.before.life a.obj ≠ .dead ∧ e.after.life a.obj ≠ .dead ∧
    (e.before.life a.obj = .live ∨ e.after.life a.obj = .live)

def NoDoubleFree (log : List Frame) : Prop :=
  ∀ pre e mid e' post, log = pre ++ e :: mid ++ e' :: post →
    ∀ o, e.op = .collect o → e'.op ≠ .collect o

def NoCorruption (h : Heap) (log : List Frame) : Prop :=
  ∀ e ∈ log, Legal h e.before e.op e.after

def AccessSafe (h : Heap) (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ u, e.op = .use u → AccessOK h e.before u

structure Six (h : Heap) (log : List Frame) : Prop where
  raceFree : RaceFree log
  noCorruption : NoCorruption h log
  noNil : NoNil log
  noUAF : NoUAF log
  noDoubleFree : NoDoubleFree log
  accessSafe : AccessSafe h log

theorem invariants {Node : Type} {P : Program Node} {flow : Node → Flow} {h : Heap}
    {p : Node} {s : State} {log : List Frame}
    (A : Accepted P flow) (R : Run P h p s log) :
    Inv h (flow p) s ∧ PrefixOK h s log := by
  induction R with
  | start =>
    rw [A.start]
    exact ⟨start h, prefixStart h⟩
  | snoc _ edge step ih =>
    have ok := A.guarded _ _ _ edge
    exact ⟨(preserve ih.1 ok step).weaken (A.follow _ _ _ edge),
      prefixSnoc ih.2 ih.1 ok step⟩

theorem SG {Node : Type} {P : Program Node} {flow : Node → Flow} {h : Heap}
    {p : Node} {s : State} {log : List Frame}
    (A : Accepted P flow) (R : Run P h p s log) :
    Six h log ∧ ∀ k, (flow p).active k →
      0 < (s.reg k).id ∧ s.life (s.reg k).id = .live := by
  obtain ⟨I, prefixOK⟩ := invariants A R
  refine ⟨⟨prefixOK.raceFree, ?_, ?_, ?_, prefixOK.noDouble, ?_⟩, ?_⟩
  · intro e mem
    exact (prefixOK.steps e mem).legal
  · intro e mem a hit
    exact ((prefixOK.steps e mem).touches a hit).nonNil
  · intro e mem a hit
    have tok := (prefixOK.steps e mem).touches a hit
    exact ⟨tok.notDeadBefore, tok.notDeadAfter, tok.liveSome⟩
  · intro e mem u eq
    have leg := (prefixOK.steps e mem).legal
    rw [eq] at leg
    exact leg
  · intro k act
    have V := I.root k act
    exact ⟨V.positive, V.live⟩

end Golemm
