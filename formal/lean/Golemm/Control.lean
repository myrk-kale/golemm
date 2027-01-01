import Golemm.Regions
import Golemm.Safety

namespace Golemm

-- Normal form of a resolved program after erasing pure computations.
-- choice covers both branches. A successful comparison is an explicit op.
inductive Code where
  | done
  | atom (op : Op)
  | seq (a b : Code)
  | choice (a b : Code)
  | repeatBody (body : Code)
  | parallel (a b : Code)
  | call (name : Nat)

structure Spec where
  area : Region
  pre : Flow
  post : Flow
  body : Code

abbrev Functions := Nat → Spec

inductive Typed (D : Functions) : Region → Flow → Code → Flow → Prop where
  | done : Typed D S f .done f
  | atom : Writes S op → check f op → Typed D S f (.atom op) (after f op)
  | seq : Typed D S f a g → Typed D S g b r → Typed D S f (.seq a b) r
  | choice : Typed D S f a r → Typed D S f b r → Typed D S f (.choice a b) r
  | loop : Typed D S f a f → Typed D S f (.repeatBody a) f
  | call (i : Nat) : Typed D (D i).area (D i).pre (.call i) (D i).post
  | parallel {L R S : Region} {f g a b u v} :
      (∀ k, L k → S k) → (∀ k, R k → S k) → Apart L R →
      Within f L → Within g R → Typed D L f a u → Typed D R g b v →
      Typed D S (join f g) (.parallel a b) empty
  | weaken : f.Weakens g → Typed D S g a u → u.Weakens r → Typed D S f a r

def Bodies (D : Functions) : Prop :=
  ∀ i, Typed D (D i).area (D i).pre (D i).body (D i).post

inductive Next (D : Functions) : Code → Op → Code → Prop where
  | atom : Next D (.atom op) op .done
  | seq : Next D a op c → Next D (.seq a b) op (.seq c b)
  | thenB : Next D (.seq .done b) .skip b
  | chooseA : Next D (.choice a b) .skip a
  | chooseB : Next D (.choice a b) .skip b
  | exit : Next D (.repeatBody a) .skip .done
  | again : Next D (.repeatBody a) .skip (.seq a (.repeatBody a))
  | enter : Next D (.call i) .skip (D i).body
  | left : Next D a op c → Next D (.parallel a b) op (.parallel c b)
  | right : Next D b op c → Next D (.parallel a b) op (.parallel a c)
  | finish : Next D (.parallel .done .done) .skip .done

variable {D : Functions} {S : Region} {f r : Flow} {a c : Code} {op : Op}

theorem doneFlow (T : Typed D S f a r) (eq : a = .done) : f.Weakens r := by
  induction T with
  | done => exact reflFlow _
  | weaken w _ v ih => exact w.trans ((ih eq).trans v)
  | _ => contradiction

theorem erase (f : Flow) : f.Weakens empty :=
  ⟨fun _ p => p.elim, fun _ _ p => p.elim, fun _ p => p.elim, fun _ p => p.elim, fun _ p => p.elim⟩

def ProgressAt (D : Functions) (S : Region) (f : Flow) (op : Op) (c : Code) (r : Flow) : Prop :=
  Writes S op ∧ check f op ∧ ∃ g, (after f op).Weakens g ∧ Typed D S g c r

theorem silent (T : Typed D S f c r) : ProgressAt D S f .skip c r :=
  ⟨trivial, trivial, f, reflFlow f, T⟩

theorem reduce (B : Bodies D) (T : Typed D S f a r) (N : Next D a op c) :
    ProgressAt D S f op c r := by
  induction T generalizing op c with
  | done => cases N
  | atom w chk =>
    cases N
    exact ⟨w, chk, _, reflFlow _, .done⟩
  | seq ta tb leftIH _ =>
    cases N with
    | seq next =>
      obtain ⟨w, C, g, v, t⟩ := leftIH next
      exact ⟨w, C, g, v, .seq t tb⟩
    | thenB => exact silent (.weaken (doneFlow ta rfl) tb (reflFlow _))
  | choice ta tb _ _ =>
    cases N with
    | chooseA => exact silent ta
    | chooseB => exact silent tb
  | loop body _ =>
    cases N with
    | exit => exact silent .done
    | again => exact silent (.seq body (.loop body))
  | call i =>
    cases N
    exact silent (B i)
  | weaken pre _ post ih =>
    obtain ⟨w, C, g, v, t⟩ := ih N
    exact ⟨w, checkMore pre C, g, (advance pre _).trans v, .weaken (reflFlow _) t post⟩
  | @parallel L R S f g a b u v l r sep A G ta tb ih jh =>
    cases N with
    | left next =>
      obtain ⟨w, C, k, q, t⟩ := ih next
      have keep := frameRule (rightFlow f g) G sep w
      have localStep := (advance (leftFlow f g) _).trans q
      exact ⟨Written l w, checkMore (leftFlow f g) C, join k g, localStep.both keep,
        .parallel l r sep ((A.after w).keep q) G t tb⟩
    | right next =>
      obtain ⟨w, C, k, q, t⟩ := jh next
      have rev : Apart R L := fun i j x y => Ne.symm (sep j i y x)
      have keep := frameRule (leftFlow f g) A rev w
      have localStep := (advance (rightFlow f g) _).trans q
      exact ⟨Written r w, checkMore (rightFlow f g) C, join f k, keep.both localStep,
        .parallel l r sep A ((G.after w).keep q) ta t⟩
    | finish => exact silent (.weaken (erase _) .done (reflFlow _))

end Golemm

namespace Golemm

-- The machine has no annotations and never consults the typing judgment.
inductive Execution (D : Functions) (h : Heap) (main : Code) :
    Code → State → List Frame → Prop where
  | start : Execution D h main main initial []
  | snoc {a s l op c t} : Execution D h main a s l →
      Next D a op c → Step h s op t → Execution D h main c t (⟨s, op, t⟩ :: l)
  | gc {a s l o t} : Execution D h main a s l →
      Step h s (.collect o) t → Execution D h main a t (⟨s, .collect o, t⟩ :: l)

private structure Label where
  code : Code
  flow : Flow

private def graph (D : Functions) (S : Region) (main : Code) (r : Flow) :
    Program Label where
  entry := ⟨main, empty⟩
  edge a op c := Typed D S a.flow a.code r ∧ (Next D a.code op c.code ∨
    (∃ o, op = .collect o ∧ a.code = c.code)) ∧
    (after a.flow op).Weakens c.flow

private theorem graphAccepted (D : Functions) (S : Region) (main : Code)
    (r : Flow) (B : Bodies D) : Accepted (graph D S main r) Label.flow := by
  refine ⟨rfl, ?_, ?_⟩
  · intro _ _ _ edge
    rcases edge.2.1 with next | ⟨o, rfl, _⟩
    · exact (reduce B edge.1 next).2.1
    · trivial
  · intro _ _ _ edge
    exact edge.2.2

variable {D : Functions} {S : Region} {main a : Code} {r : Flow}
         {h : Heap} {s : State} {log : List Frame}

private theorem annotate (B : Bodies D) (T : Typed D S empty main r)
    (E : Execution D h main a s log) :
    ∃ f, Typed D S f a r ∧ Run (graph D S main r) h ⟨a, f⟩ s log := by
  induction E with
  | start => exact ⟨empty, T, .start⟩
  | snoc _ step dyn ih =>
    obtain ⟨f, ty, run⟩ := ih
    obtain ⟨_, _, g, w, residual⟩ := reduce B ty step
    exact ⟨g, residual, .snoc run ⟨ty, Or.inl step, w⟩ dyn⟩
  | gc _ dyn ih =>
    obtain ⟨f, ty, run⟩ := ih
    exact ⟨f, ty, .snoc run ⟨ty, Or.inr ⟨_, rfl, rfl⟩, reflFlow _⟩ dyn⟩

theorem soundness (B : Bodies D) (T : Typed D S empty main r)
    (E : Execution D h main a s log) : Six h log ∧
      ∃ f, Typed D S f a r ∧ ∀ k, f.active k →
        0 < (s.reg k).id ∧ s.life (s.reg k).id = .live := by
  obtain ⟨f, ty, run⟩ := annotate B T E
  obtain ⟨safe, roots⟩ := SG (graphAccepted D S main r B) run
  exact ⟨safe, f, ty, roots⟩

end Golemm

namespace Golemm

theorem touchesRegion {s t : State} {f : Flow} {S : Region} {op : Op} {a : Touch}
    (inside : Within f S) (w : Writes S op) (ok : check f op) (hit : Hits ⟨s, op, t⟩ a) :
    ∃ k, S k ∧ k.thread = a.actor := by
  cases hit with
  | use | push | readOld | writeNew | borrow | moveCh | transferOut | recvCh =>
    exact ⟨_, inside.1 _ ok.1, rfl⟩
  | moveVal => exact ⟨_, inside.1 _ ok.2.2.1, rfl⟩
  | recvVal => exact ⟨_, w, rfl⟩

private theorem sameStateOwner {h : Heap} {s s' : State} {f : Flow} {op : Op} {a : Touch}
    (I : Inv h f s) (C : check f op) (D : Step h s op s')
    (ha : Hits ⟨s, op, s'⟩ a) (ns : a.sync = false) (noTransit : s.life a.obj ≠ .transit) :
    (s.life a.obj = .live ∧ s.owner a.obj = a.actor) ∨
    (s.life a.obj = .unused ∧ (h a.obj).owner = a.actor) := by
  cases ha with
  | @use _ _ u =>
    cases D
    dsimp only at ns
    have A := access I C
    have p := A.permission
    rw [ns] at p
    exact Or.inl ⟨A.base.live, p.1⟩
  | @push _ _ x y =>
    cases D
    have V := I.root _ C.1
    exact Or.inl ⟨V.live, (V.privateAccess (by simp [C.2.1])).1⟩
  | @readOld _ _ x y =>
    cases D
    have V := I.root _ C.1
    exact Or.inl ⟨V.live, (V.privateAccess (by simp [C.2.1])).1⟩
  | @writeNew _ _ x y =>
    cases D with
    | @grow _ _ v A _ =>
      refine Or.inr ⟨by simpa [State.set] using A.newId, ?_⟩
      simp only [State.set, ite_true]
      rw [A.metadata]
      exact C.2.2.2
  | @borrow _ _ x =>
    cases D
    dsimp only at ns
    have V := I.root _ C.1
    have hp := V.anyAccess
    rw [ns] at hp
    exact Or.inl ⟨V.live, hp.1⟩
  | moveCh => simp at ns
  | @moveVal _ _ ch x =>
    cases D
    have V := I.root _ C.2.2.1
    exact Or.inl ⟨V.live, (V.privateAccess C.2.2.2.2.2).1⟩
  | @transferOut _ _ x =>
    cases D
    have V := I.root _ C.1
    exact Or.inl ⟨V.live, (V.privateAccess C.2.2.2).1⟩
  | recvCh => simp at ns
  | @recvVal _ _ ch dst =>
    cases D with
    | @recvMove _ _ v R =>
      simp [install, State.set] at noTransit
      exact (noTransit R.inTransit).elim

-- Regions must be apart by goroutine, not merely by variable name.
-- This covers different variables that alias the very same buffer.
theorem siblings {D : Functions} {L R : Region} {f g u v : Flow}
    {a b a' b' : Code} {h : Heap} {s s' t' : State} {op oq : Op} {x y : Touch}
    (B : Bodies D) (sep : Apart L R) (lf : Within f L) (rg : Within g R)
    (lt : Typed D L f a u) (rt : Typed D R g b v)
    (il : Inv h f s) (ir : Inv h g s)
    (nl : Next D a op a') (nr : Next D b oq b')
    (dl : Step h s op s') (dr : Step h s oq t')
    (hx : Hits ⟨s, op, s'⟩ x) (hy : Hits ⟨s, oq, t'⟩ y)
    (noTransit : s.life x.obj ≠ .transit) :
    ¬ Conflict x y := by
  have pl := reduce B lt nl
  have pr := reduce B rt nr
  obtain ⟨i, left, eq⟩ := touchesRegion lf pl.1 pl.2.1 hx
  obtain ⟨j, right, eq'⟩ := touchesRegion rg pr.1 pr.2.1 hy
  intro ⟨hobj, hne, _, nsx, nsy⟩
  have ox := sameStateOwner il pl.2.1 dl hx nsx noTransit
  have oy := sameStateOwner ir pr.2.1 dr hy nsy (hobj ▸ noTransit)
  rw [← hobj] at oy
  have same : x.actor = y.actor := by
    rcases ox with ⟨lx, ox⟩ | ⟨ux, ox⟩ <;> rcases oy with ⟨ly, oy⟩ | ⟨uy, oy⟩
    · exact ox.symm.trans oy
    · rw [lx] at uy; contradiction
    · rw [ux] at ly; contradiction
    · exact ox.symm.trans oy
  exact sep i j left right (eq.trans (same.trans eq'.symm))

end Golemm
