import Golemm.Access

namespace Golemm

structure Frame where
  before : State
  op : Op
  after : State

structure Touch where
  actor : Nat
  obj : Nat
  write : Bool
  sync : Bool

inductive Hits : Frame → Touch → Prop where
  | use {s t u} : Hits ⟨s, .use u, t⟩
      ⟨u.base.thread, (s.reg u.base).id, u.write, decide (u.mode = .sync)⟩
  | push {s t x y} : Hits ⟨s, .push x y, t⟩ ⟨x.thread, (s.reg x).id, true, false⟩
  | readOld {s t x y} : Hits ⟨s, .grow x y, t⟩ ⟨x.thread, (s.reg x).id, false, false⟩
  | writeNew {s t x y} : Hits ⟨s, .grow x y, t⟩ ⟨x.thread, (t.reg y).id, true, false⟩
  | borrow {s t x} : Hits ⟨s, .borrow x, t⟩
      ⟨x.thread, (s.reg x).id, false, decide (x.ty.kind = .channel)⟩
  | moveCh {s t ch x} : Hits ⟨s, .move ch x, t⟩ ⟨ch.thread, (s.reg ch).id, true, true⟩
  | moveVal {s t ch x} : Hits ⟨s, .move ch x, t⟩ ⟨x.thread, (s.reg x).id, true, false⟩
  | transferOut {s t x} : Hits ⟨s, .transferOut x, t⟩ ⟨x.thread, (s.reg x).id, true, false⟩
  | recvCh {s t ch dst} : Hits ⟨s, .recvMove ch dst, t⟩ ⟨ch.thread, (s.reg ch).id, false, true⟩
  | recvVal {s t ch dst} : Hits ⟨s, .recvMove ch dst, t⟩ ⟨dst.thread, (t.reg dst).id, true, false⟩

def Handoff (e : Frame) (o : Nat) : Prop :=
  ∃ s ch dst t, e = ⟨s, .recvMove ch dst, t⟩ ∧ (t.reg dst).id = o

structure TouchOK (h : Heap) (s t : State) (a : Touch) : Prop where
  nonNil : 0 < a.obj
  notDeadBefore : s.life a.obj ≠ .dead
  notDeadAfter : t.life a.obj ≠ .dead
  liveSome : s.life a.obj = .live ∨ t.life a.obj = .live
  ownerNow : a.sync = false → t.owner a.obj = a.actor
  permNow : Permission t (h a.obj) a.obj a.actor a.sync

structure StepSafe (h : Heap) (e : Frame) : Prop where
  legal : Legal h e.before e.op e.after
  touches : ∀ a, Hits e a → TouchOK h e.before e.after a

def Conflict (x y : Touch) : Prop :=
  x.obj = y.obj ∧ x.actor ≠ y.actor ∧ (x.write = true ∨ y.write = true) ∧
  x.sync = false ∧ y.sync = false

def RaceFree (log : List Frame) : Prop :=
  (∀ e ∈ log, ∀ a b, Hits e a → Hits e b → ¬ Conflict a b) ∧
  (∀ pre e2 mid e1 post, log = pre ++ e2 :: mid ++ e1 :: post →
    ∀ a b, Hits e1 a → Hits e2 b → Conflict a b →
    ∃ m ∈ e2 :: mid, Handoff m a.obj)

variable {h : Heap} {s t : State} {f : Flow} {op : Op}

theorem deadStays (I : Inv h f s) (C : check f op) (D : Step h s op t)
    {o : Nat} (dead : s.life o = .dead) : t.life o = .dead := by
  cases D with
  | @fresh _ v A =>
    have ne : o ≠ v.id := fun eq => by rw [eq, A.newId] at dead; contradiction
    simp [install, State.set, State.own, State.mark, ne, dead]
  | @grow _ _ v A _ =>
    have ne : o ≠ v.id := fun eq => by rw [eq, A.newId] at dead; contradiction
    simp [State.set, State.own, State.mark, ne, dead]
  | @recvMove _ _ v R =>
    have ne : o ≠ v.id := fun eq => by rw [eq, R.inTransit] at dead; contradiction
    simp [install, State.set, State.own, State.mark, ne, dead]
  | @move _ x =>
    have V := I.root x C.2.2.1
    have ne : o ≠ (s.reg x).id := fun eq => by rw [eq, V.live] at dead; contradiction
    simp [State.set, State.mark, ne, dead]
  | @transferOut x =>
    have V := I.root x C.1
    have ne : o ≠ (s.reg x).id := fun eq => by rw [eq, V.live] at dead; contradiction
    simp [State.set, State.mark, ne, dead]
  | @collect o' live _ =>
    have ne : o ≠ o' := fun eq => by rw [eq, live] at dead; contradiction
    simp [State.mark, ne, dead]
  | _ => exact dead

theorem allocatedStays (D : Step h s op t) {o : Nat} (alloc : s.life o ≠ .unused) :
    t.life o ≠ .unused := by
  cases D with
  | @fresh _ v _ | @grow _ _ v _ _ | @recvMove _ _ v _ =>
    by_cases eq : o = v.id <;> simp [install, State.set, State.own, State.mark, eq, alloc]
  | @move _ x | @transferOut x =>
    by_cases eq : o = (s.reg x).id <;> simp [State.set, State.mark, eq, alloc]
  | @collect o' _ _ =>
    by_cases eq : o = o' <;> simp [State.mark, eq, alloc]
  | _ => exact alloc

theorem certification (I : Inv h f s) (C : check f op) (D : Step h s op t) :
    StepSafe h ⟨s, op, t⟩ := by
  have L := legal I C D
  refine ⟨L, ?_⟩
  intro a hit
  cases hit with
  | @use _ _ u =>
    cases D
    have A := access I C
    refine ⟨A.base.positive, by rw [A.base.live]; decide, by rw [A.base.live]; decide,
      Or.inl A.base.live, ?_, A.permission⟩
    intro ns
    dsimp only at ns
    have p := A.permission
    rw [ns] at p
    exact p.1
  | @push _ _ x y =>
    cases D
    have V := I.root x C.1
    have hp : Permission (s.set y { s.reg x with len := (s.reg x).len + 1 })
        (h (s.reg x).id) (s.reg x).id x.thread false :=
      V.privateAccess (by simp [C.2.1])
    refine ⟨V.positive, by simp [V.live], by simp [State.set, V.live], Or.inl V.live, ?_, hp⟩
    intro _
    exact hp.1
  | @readOld _ _ x y =>
    cases D with
    | @grow _ _ v A _ =>
      have V := I.root x C.1
      have ne : (s.reg x).id ≠ v.id := by
        intro eq
        have l := V.live
        rw [eq, A.newId] at l
        contradiction
      have hp : Permission (((s.mark v.id .live).own v.id y.thread).set y {v with len := (s.reg x).len + 1})
          (h (s.reg x).id) (s.reg x).id x.thread false := by
        have p0 := V.privateAccess (by simp [C.2.1])
        simpa [Permission, State.set, State.own, ne] using p0
      refine ⟨V.positive, by simp [V.live],
        by simp [State.set, State.own, State.mark, ne, V.live], Or.inl V.live, ?_, hp⟩
      intro _
      exact hp.1
  | @writeNew _ _ x y =>
    cases D with
    | @grow _ _ v A size =>
      have J := preserve I C (.grow A size)
      have W := J.root y (by simp [after, Flow.put])
      have hp : Permission (((s.mark v.id .live).own v.id y.thread).set y {v with len := (s.reg x).len + 1})
          (h v.id) v.id x.thread false := by
        rw [← C.2.2.2]
        simpa [State.set] using W.privateAccess (by simp [C.2.2.1, C.2.1])
      refine ⟨by simpa [State.set] using W.positive,
        by simp [State.set, A.newId],
        by simp [State.set, State.own, State.mark],
        Or.inr (by simp [State.set, State.own, State.mark]), ?_, by simpa [State.set] using hp⟩
      intro _
      simpa [State.set] using hp.1
  | @borrow _ _ x =>
    cases D
    have V := I.root x C.1
    have hp := V.anyAccess
    refine ⟨V.positive, by simp [V.live], by simp [V.live], Or.inl V.live, ?_, hp⟩
    intro ns
    dsimp only at ns
    rw [ns] at hp
    exact hp.1
  | @moveCh _ _ ch x =>
    cases D
    have Vch := I.root ch C.1
    have Vx := I.root x C.2.2.1
    have ne : (s.reg ch).id ≠ (s.reg x).id := by
      intro eq
      have h1 := Vch.tag
      have h2 := Vx.tag
      rw [eq] at h1
      have hty := h1.symm.trans h2
      have hk := congrArg Ty.kind hty
      rw [C.2.1] at hk
      exact C.2.2.2.2.2 hk.symm
    have hp : Permission ((s.mark (s.reg x).id .transit).set x ⟨0, 0, 0⟩)
        (h (s.reg ch).id) (s.reg ch).id ch.thread true := by
      simp [Permission, Vch.tag, C.2.1]
    refine ⟨Vch.positive, by simp [Vch.live],
      by simp [State.set, State.mark, ne, Vch.live], Or.inl Vch.live,
      fun h => by contradiction, hp⟩
  | @moveVal _ _ ch x =>
    cases D
    have Vx := I.root x C.2.2.1
    have hp : Permission ((s.mark (s.reg x).id .transit).set x ⟨0, 0, 0⟩)
        (h (s.reg x).id) (s.reg x).id x.thread false :=
      Vx.privateAccess C.2.2.2.2.2
    refine ⟨Vx.positive, by simp [Vx.live],
      by simp [State.set, State.mark], Or.inl Vx.live, ?_, hp⟩
    intro _
    exact hp.1
  | @transferOut _ _ x =>
    cases D
    have Vx := I.root x C.1
    have hp : Permission ((s.mark (s.reg x).id .transit).set x ⟨0, 0, 0⟩)
        (h (s.reg x).id) (s.reg x).id x.thread false :=
      Vx.privateAccess C.2.2.2
    refine ⟨Vx.positive, by simp [Vx.live],
      by simp [State.set, State.mark], Or.inl Vx.live, ?_, hp⟩
    intro _
    exact hp.1
  | @recvCh _ _ ch dst =>
    cases D with
    | @recvMove _ _ v R =>
      have Vch := I.root ch C.1
      have ne : (s.reg ch).id ≠ v.id := by
        intro eq
        have l := Vch.live
        rw [eq, R.inTransit] at l
        contradiction
      have hp : Permission (install s dst v) (h (s.reg ch).id) (s.reg ch).id ch.thread true := by
        simp [Permission, Vch.tag, C.2.1]
      refine ⟨Vch.positive, by simp [Vch.live],
        by simp [install, State.set, State.own, State.mark, ne, Vch.live], Or.inl Vch.live,
        fun h => by contradiction, hp⟩
  | @recvVal _ _ ch dst =>
    cases D with
    | @recvMove _ _ v R =>
      have J := preserve I C (.recvMove R)
      have W := J.root dst (by simp [after, Flow.put])
      have hp : Permission (install s dst v) (h v.id) v.id dst.thread false := by
        simpa [install, State.set] using W.privateAccess C.2.2.2
      refine ⟨by simpa [install, State.set] using W.positive,
        by simp [install, State.set, R.inTransit],
        by simp [install, State.set, State.own, State.mark],
        Or.inr (by simp [install, State.set, State.own, State.mark]), ?_,
        by simpa [install, State.set] using hp⟩
      intro _
      simpa [install, State.set] using hp.1

theorem sameFrameNoConflict (e : Frame) :
    ∀ a b, Hits e a → Hits e b → ¬ Conflict a b := by
  intro a b ha hb ⟨_, hne, _, hsa, hsb⟩
  cases ha <;> cases hb <;> simp at hsa hsb hne
  all_goals exact hne rfl

structure PrefixOK (h : Heap) (s : State) (log : List Frame) : Prop where
  steps : ∀ e ∈ log, StepSafe h e
  dead : ∀ e ∈ log, ∀ o, e.op = .collect o → s.life o = .dead
  noDouble : ∀ pre e mid e' post, log = pre ++ e :: mid ++ e' :: post →
    ∀ o, e.op = .collect o → e'.op ≠ .collect o
  allocated : ∀ e ∈ log, ∀ a, Hits e a → s.life a.obj ≠ .unused
  ownerLog : ∀ pre e1 post, log = pre ++ e1 :: post →
    ∀ a, Hits e1 a → a.sync = false →
    s.owner a.obj = a.actor ∨ ∃ m ∈ pre, Handoff m a.obj
  raceFree : RaceFree log

theorem prefixStart (h : Heap) : PrefixOK h initial [] := by
  refine ⟨(fun _ m => by cases m), (fun _ m => by cases m), ?_, (fun _ m => by cases m), ?_, ?_⟩
  · intro pre e mid e' post eq
    cases pre <;> simp at eq
  · intro pre e1 post eq
    cases pre <;> simp at eq
  · refine ⟨(fun _ m => by cases m), ?_⟩
    intro pre e2 mid e1 post eq
    cases pre <;> simp at eq

theorem touchBeforeOwner (I : Inv h f s) (C : check f op) (D : Step h s op t)
    {b : Touch} (hb : Hits ⟨s, op, t⟩ b) (ns : b.sync = false)
    (notRecv : ¬ Handoff ⟨s, op, t⟩ b.obj)
    (alloc : s.life b.obj ≠ .unused) :
    s.owner b.obj = b.actor := by
  cases hb with
  | @use _ _ u =>
    cases D
    have A := access I C
    dsimp only at ns
    have p := A.permission
    rw [ns] at p
    exact p.1
  | @push _ _ x y =>
    cases D
    exact (I.root x C.1).privateAccess (by simp [C.2.1]) |>.1
  | @readOld _ _ x y =>
    cases D
    exact (I.root x C.1).privateAccess (by simp [C.2.1]) |>.1
  | @writeNew _ _ x y =>
    cases D with
    | @grow _ _ v A _ =>
      simp [State.set] at alloc
      exact (alloc A.newId).elim
  | @borrow _ _ x =>
    cases D
    have hp := (I.root x C.1).anyAccess
    dsimp only at ns
    rw [ns] at hp
    exact hp.1
  | moveCh => simp at ns
  | @moveVal _ _ ch x =>
    cases D
    exact (I.root x C.2.2.1).privateAccess C.2.2.2.2.2 |>.1
  | @transferOut _ _ x =>
    cases D
    exact (I.root x C.1).privateAccess C.2.2.2 |>.1
  | recvCh => simp at ns
  | @recvVal _ _ ch dst =>
    exact (notRecv ⟨s, ch, dst, t, rfl, rfl⟩).elim

theorem prefixSnoc {log : List Frame} (P : PrefixOK h s log)
    (I : Inv h f s) (C : check f op) (D : Step h s op t) :
    PrefixOK h t (⟨s, op, t⟩ :: log) := by
  have S := certification I C D
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact S
    · exact P.steps e old
  · intro e mem o eq
    rcases List.mem_cons.mp mem with rfl | old
    · subst eq
      cases D with
      | collect _ _ => simp [State.mark]
    · exact deadStays I C D (P.dead e old o eq)
  · intro pre e mid e' post eq o op1
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      intro op2
      have dead : s.life o = .dead := P.dead e' (by simp) o op2
      cases op1
      cases D with
      | collect live _ => rw [live] at dead; contradiction
    | cons _ pre' =>
      simp only [List.cons_append, List.cons.injEq] at eq
      exact P.noDouble pre' e mid e' post eq.2 o op1
  · intro e mem a ha
    rcases List.mem_cons.mp mem with rfl | old
    · have tok := S.touches a ha
      rcases tok.liveSome with l | l
      · exact allocatedStays D (by rw [l]; decide)
      · rw [l]; decide
    · exact allocatedStays D (P.allocated e old a ha)
  · intro pre e1 post eq a ha nsa
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact Or.inl ((S.touches a ha).ownerNow nsa)
    | cons head pre' =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl, hlog⟩ := eq
      have hold := P.ownerLog pre' e1 post hlog a ha nsa
      rcases hold with hown | ⟨m, hm, hho⟩
      · have halloc : s.life a.obj ≠ .unused :=
          P.allocated e1 (by rw [hlog]; simp) a ha
        cases D with
        | @fresh k v A =>
          have ne : a.obj ≠ v.id := fun e => halloc (e ▸ A.newId)
          exact Or.inl (by simpa [install, State.set, State.own, ne] using hown)
        | @grow x y v A _ =>
          have ne : a.obj ≠ v.id := fun e => halloc (e ▸ A.newId)
          exact Or.inl (by simpa [State.set, State.own, ne] using hown)
        | @recvMove ch dst v R =>
          by_cases eobj : a.obj = v.id
          · refine Or.inr ⟨⟨s, .recvMove ch dst, install s dst v⟩, by simp, ?_⟩
            exact ⟨s, ch, dst, install s dst v, rfl, by simp [install, State.set, eobj]⟩
          · exact Or.inl (by simpa [install, State.set, State.own, eobj] using hown)
        | _ => exact Or.inl hown
      · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hho⟩
  · constructor
    · intro e mem a b ha hb
      rcases List.mem_cons.mp mem with rfl | old
      · exact sameFrameNoConflict _ a b ha hb
      · exact P.raceFree.1 e old a b ha hb
    · intro pre e2 mid e1 post eq a b ha hb conf
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        rcases P.ownerLog mid e1 post rfl a ha conf.2.2.2.1 with hown | ⟨m, hm, hho⟩
        · by_cases hho : Handoff ⟨s, op, t⟩ a.obj
          · exact ⟨⟨s, op, t⟩, List.mem_cons_self _ _, hho⟩
          · have halloc : s.life b.obj ≠ .unused := by
              rw [← conf.1]
              exact P.allocated e1 (by simp) a ha
            have hownB := touchBeforeOwner I C D hb conf.2.2.2.2
              (by rw [← conf.1]; exact hho) halloc
            rw [← conf.1, hown] at hownB
            exact (conf.2.1 hownB).elim
        · exact ⟨m, List.mem_cons_of_mem _ hm, hho⟩
      | cons _ pre' =>
        simp only [List.cons_append, List.cons.injEq] at eq
        exact P.raceFree.2 pre' e2 mid e1 post eq.2 a b ha hb conf

end Golemm
