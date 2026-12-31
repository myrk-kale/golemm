import Golemm.Access

namespace Golemm

-- An instruction graph can be infinite (recursion, dynamic goroutines).
-- Node identities encode control only. Its edges do not inspect the heap.
structure Program (Node : Type) where
  entry : Node
  edge : Node → Op → Node → Prop

structure Accepted {N : Type} (p : Program N) (f : N → Flow) : Prop where
  init : f p.entry = empty
  typed : ∀ {n op m}, p.edge n op m → check (f n) op
  join : ∀ {n op m}, p.edge n op m → (after (f n) op).Weakens (f m)

structure Frame where
  before : State
  op : Op
  post : State

inductive Run {N : Type} (p : Program N) (h : Heap) : N → State → List Frame → Prop where
  | start : Run p h p.entry initial []
  | snoc {n m s op t l} : Run p h n s l → p.edge n op m → Step h s op t →
      Run p h m t (⟨s,op,t⟩ :: l)

structure Touch where
  obj : Nat
  actor : Nat
  sync : Bool
  write : Bool

-- Reads of private descriptors and scalar registers have disjoint slot
-- identities (thread, activation, variable). Hits below refer to targets.
inductive Hits : Frame → Touch → Prop where
  | use {s t u} : Hits ⟨s,.use u,t⟩
      ⟨(s.reg u.base).id,u.base.thread,decide (u.mode = .sync),u.write⟩
  | push {s t x y} : Hits ⟨s,.push x y,t⟩ ⟨(t.reg y).id,x.thread,false,true⟩
  | readOld {s t x y} : Hits ⟨s,.grow x y,t⟩ ⟨(s.reg x).id,x.thread,false,false⟩
  | writeNew {s t x y} : Hits ⟨s,.grow x y,t⟩ ⟨(t.reg y).id,x.thread,false,true⟩

def Released (e : Frame) (o : Nat) := e.op = .collect o

structure Authorized (h : Heap) (e : Frame) (a : Touch) : Prop where
  positive : 0 < a.obj
  live : e.post.life a.obj = .live
  permission : Permission (h a.obj) a.actor a.sync

structure Certified (h : Heap) (e : Frame) : Prop where
  legal : Legal h e.before e.op e.post
  postLife : ∀ a, Hits e a → Authorized h e a

variable {h : Heap} {s t : State} {op : Op} {o : Nat}

theorem deadStays (D : Step h s op t) (dead : s.life o = .dead) : t.life o = .dead := by
  cases D with
  | fresh A | grow A _ =>
    have ne : o ≠ _ := fun eq => by
      have clash := dead.symm.trans (eq ▸ A.newId : s.life o = .unused)
      contradiction
    simp [install, State.set, State.mark, ne, dead]
  | collect =>
    simp [State.mark, dead]
  | _ => exact dead

theorem certification {f : Flow} (I : Inv h f s) (C : check f op) (D : Step h s op t) :
    Certified h ⟨s,op,t⟩ := by
  have L := legal I C D
  refine ⟨L, ?_⟩
  intro a hit
  cases hit with
  | use =>
    cases D
    exact ⟨L.base.positive,L.base.live,L.permission⟩
  | push | writeNew => exact ⟨L.dest.positive,L.dest.live,L.dstPrivate⟩
  | readOld =>
    have live := L.source.live
    cases D with
    | grow A size =>
      refine ⟨L.source.positive, ?_, L.srcPrivate⟩
      simp [State.set, State.mark, live]

def Conflict (a b : Touch) : Prop :=
  a.obj = b.obj ∧ (a.write = true ∨ b.write = true) ∧
  (a.sync = false ∨ b.sync = false)

theorem oneOwner {e d : Frame} {a b : Touch}
    (X : Authorized h e a) (Y : Authorized h d b) (c : Conflict a b) :
    a.actor = b.actor := by
  have x := X.permission
  have y := Y.permission
  rw [c.1] at x
  have sync := c.2.2
  cases sa : a.sync <;> cases sb : b.sync <;>
    simp [Permission, sa, sb] at x y sync
  · exact x.1.symm.trans y.1
  · exact (x.2 y).elim
  · exact (y.2 x).elim

structure Later (next prev : Frame) : Prop where
  noDoubleFree : ∀ o, Released prev o → ¬ Released next o
  noUseAfterFree : ∀ a, Hits next a → ¬ Released prev a.obj

structure PrefixOK (h : Heap) (s : State) (log : List Frame) : Prop where
  certified : ∀ e ∈ log, Certified h e
  retired : ∀ e ∈ log, ∀ o, Released e o → s.life o = .dead
  chronology : log.Pairwise Later

variable {N : Type} {p : Program N} {f : N → Flow} {n : N} {log : List Frame}

theorem inductionSG (A : Accepted p f) (R : Run p h n s log) :
    Inv h (f n) s ∧ PrefixOK h s log := by
  induction R with
  | start =>
    rw [A.init]
    exact ⟨start h, by constructor <;> simp⟩
  | @snoc n m s op t l run edge D ih =>
    obtain ⟨I, P⟩ := ih
    have C := A.typed edge
    have E := certification I C D
    refine ⟨(preserve I C D).weaken (A.join edge), ?_, ?_, ?_⟩
    · intro e mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact E
      · exact P.certified _ old
    · intro e mem o freed
      rcases List.mem_cons.mp mem with rfl | old
      · change op = .collect o at freed
        subst op
        cases D
        simp [State.mark]
      · exact deadStays D (P.retired _ old o freed)
    · apply List.pairwise_cons.mpr
      refine ⟨?_,P.chronology⟩
      intro e mem
      constructor
      · intro o earlier now
        have dead := P.retired _ mem o earlier
        change op = .collect o at now
        subst op
        cases D with
        | collect live _ => rw [dead] at live; contradiction
      · intro a hit earlier
        have dead := deadStays D (P.retired _ mem _ earlier)
        have live : t.life a.obj = .live := (E.postLife a hit).live
        rw [dead] at live
        contradiction

end Golemm
