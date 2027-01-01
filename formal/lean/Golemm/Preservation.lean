import Golemm.Model

namespace Golemm

structure Valid (h : Heap) (s : State) (k : Reg) (v : Value) : Prop where
  positive : 0 < v.id
  live : s.life v.id = .live
  tag : (h v.id).ty = k.ty
  owns : s.owner v.id = k.thread ∨ k.ty.kind = .channel
  fits : v.len ≤ (h v.id).extent
  bounded : (h v.id).extent ≤ maxInt
  fixed : fixedSize k.ty.kind v.len

def Range (s : State) (i a : Reg) : Prop :=
  0 ≤ (s.reg i).word ∧ (s.reg i).word < ((s.reg a).len : Int)

structure Inv (h : Heap) (f : Flow) (s : State) : Prop where
  root : ∀ k, f.active k → Valid h s k (s.reg k)
  bounds : ∀ i a, f.fact i a → Range s i a
  low : ∀ i, f.nonneg i → 0 ≤ (s.reg i).word
  ltMax : ∀ i, f.room i → (s.reg i).word < (maxInt : Int)
  uniq : ∀ k, f.active k → f.unique k → ∀ j, f.active j → (s.reg j).id = (s.reg k).id → j = k

variable {h : Heap} {f r : Flow} {s t : State} {k a i : Reg} {v : Value}

theorem start (h : Heap) : Inv h empty initial :=
  ⟨fun _ p => p.elim, fun _ _ p => p.elim, fun _ p => p.elim, fun _ p => p.elim, fun _ p => p.elim⟩

theorem Inv.weaken (I : Inv h f s) (w : f.Weakens r) : Inv h r s :=
  ⟨fun j p => I.root j (w.1 j p), fun j b p => I.bounds j b (w.2.1 j b p),
   fun j p => I.low j (w.2.2.1 j p), fun j p => I.ltMax j (w.2.2.2.1 j p),
   fun k ak uk j aj eq => I.uniq k (w.1 k ak) (w.2.2.2.2 k uk) j (w.1 j aj) eq⟩

theorem Inv.unalias (I : Inv h f s) (x : Reg) : Inv h (f.unalias x) s :=
  ⟨I.root, I.bounds, I.low, I.ltMax, fun k ak uk => I.uniq k ak uk.2⟩

theorem Inv.put (I : Inv h f s) (alive low uniq : Prop)
    (A : alive → Valid h s k v) (L : low → 0 ≤ v.word)
    (Unew : alive → uniq → ∀ j, j ≠ k → f.active j → (s.reg j).id ≠ v.id)
    (Uold : alive → ∀ u, u ≠ k → f.active u → f.unique u → (s.reg u).id ≠ v.id) :
    Inv h (f.put k alive low uniq) (s.set k v) := by
  constructor
  · intro j act
    by_cases e : j = k
    · subst j
      simp [Flow.put] at act
      simpa [State.set] using (show Valid h (s.set k v) k v from
        { A act with live := (A act).live })
    · simp [Flow.put, e] at act
      have V := I.root j act
      simpa [State.set, e] using (show Valid h (s.set k v) j (s.reg j) from
        { V with live := V.live })
  · rintro j b ⟨ne, nb, p⟩
    simpa [Range, State.set, ne, nb] using I.bounds j b p
  · intro j p
    by_cases e : j = k
    · subst j
      simp [Flow.put] at p
      simpa [State.set] using L p
    · simp [Flow.put, e] at p
      simpa [State.set, e] using I.low j p
  · rintro j ⟨ne, p⟩
    simpa [State.set, ne] using I.ltMax j p
  · intro u hau hu j hj eq
    by_cases eu : u = k
    · subst u
      simp [Flow.put] at hau hu
      by_cases ej : j = k
      · exact ej
      · simp [Flow.put, ej] at hj
        simp [State.set, ej] at eq
        exact (Unew hau hu j ej hj eq).elim
    · simp [Flow.put, eu] at hau hu
      by_cases ej : j = k
      · subst j
        simp [Flow.put] at hj
        simp [State.set, eu] at eq
        exact ((Uold hj u eu hau hu) eq.symm).elim
      · simp [Flow.put, ej] at hj
        simp [State.set, eu, ej] at eq
        exact I.uniq u hau hu j hj eq

theorem Inv.mark (I : Inv h f s) {o : Nat} (l : Life)
    (absent : ∀ j, f.active j → (s.reg j).id ≠ o) :
    Inv h f (s.mark o l) := by
  refine ⟨?_, I.bounds, I.low, I.ltMax, I.uniq⟩
  intro j p
  have V := I.root j p
  exact { V with live := by simp [State.mark, absent j p, V.live] }

theorem Inv.own (I : Inv h f s) {o th : Nat}
    (absent : ∀ j, f.active j → (s.reg j).id ≠ o) :
    Inv h f (s.own o th) := by
  refine ⟨?_, I.bounds, I.low, I.ltMax, I.uniq⟩
  intro j p
  have V := I.root j p
  exact { V with owns := by simp [State.own, absent j p]; exact V.owns }

theorem Inv.reserve (I : Inv h f s) (A : Alloc h s k v) :
    Inv h f ((s.mark v.id .live).own v.id k.thread) := by
  have absent : ∀ j, f.active j → (s.reg j).id ≠ v.id := by
    intro j p eq
    have l := (I.root j p).live
    rw [eq, A.newId] at l
    contradiction
  exact (I.mark .live absent).own absent

theorem Inv.reserveTransfer (I : Inv h f s) (R : RecvTransfer h s k v) :
    Inv h f ((s.mark v.id .live).own v.id k.thread) := by
  have absent : ∀ j, f.active j → (s.reg j).id ≠ v.id := by
    intro j p eq
    have l := (I.root j p).live
    rw [eq, R.inTransit] at l
    contradiction
  exact (I.mark .live absent).own absent

theorem Inv.learn (I : Inv h f s) (active : f.active a) (p : Range s i a) :
    Inv h (f.learn i a) s := by
  refine ⟨I.root, ?_, I.low, ?_, I.uniq⟩
  · rintro j b (⟨rfl, rfl⟩ | old)
    · exact p
    · exact I.bounds _ _ old
  · rintro j (rfl | old)
    · have V := I.root a active
      have le := Nat.le_trans V.fits V.bounded
      have lt := p.2
      omega
    · exact I.ltMax _ old

theorem Alloc.valid (A : Alloc h s k v) :
    Valid h ((s.mark v.id .live).own v.id k.thread) k v :=
  ⟨A.positive, by simp [State.own, State.mark], by rw [A.metadata],
   Or.inl (by simp [State.own]), by simp [A.metadata],
   by simpa [A.metadata] using A.bounded, A.size⟩

theorem RecvTransfer.valid (R : RecvTransfer h s k v) :
    Valid h ((s.mark v.id .live).own v.id k.thread) k v :=
  ⟨R.positive, by simp [State.own, State.mark], R.metadata,
   Or.inl (by simp [State.own]), R.fits, R.bounded, R.size⟩

theorem resized {x y : Reg} (V : Valid h s x v)
    (buf : x.ty.kind = .buffer) (ty : y.ty = x.ty) (owner : y.thread = x.thread)
    {n : Nat} (cap : n ≤ (h v.id).extent) :
    Valid h s y {v with len := n} := by
  refine ⟨V.positive, V.live, V.tag.trans ty.symm, ?_, cap, V.bounded, ?_⟩
  · rw [owner, ty]
    exact V.owns
  · simp [fixedSize, ty, buf]

theorem counter (I : Inv h f s) (p : check f (.inc i)) :
    nextWord (s.reg i).word = (s.reg i).word + 1 ∧
    0 ≤ nextWord (s.reg i).word ∧ nextWord (s.reg i).word ≤ (maxInt : Int) := by
  have lo := I.low i p.2.2.1
  have hi := I.ltMax i p.2.2.2
  rw [nextWord, if_neg (Int.ne_of_lt hi)]
  omega

theorem preserve {op : Op} (I : Inv h f s) (C : check f op) (D : Step h s op t) :
    Inv h (after f op) t := by
  cases D with
  | @fresh k v A =>
    have absent : ∀ j, f.active j → (s.reg j).id ≠ v.id := by
      intro j p eq
      have l := (I.root j p).live
      rw [eq, A.newId] at l
      contradiction
    apply (I.reserve A).put True False (k.ty.kind ≠ .channel) (fun _ => A.valid) False.elim
    · intro _ _ j _ hj eq
      exact absent j hj eq
    · intro _ u _ hau _ eq
      exact absent u hau eq
  | @alias x y =>
    obtain ⟨act, ty, _, same⟩ := C
    have V := I.root _ act
    refine (I.unalias x).put True False False ?_ False.elim (fun _ h => h.elim) ?_
    · intro _
      refine ⟨V.positive, V.live, V.tag.trans ty.symm, ?_, V.fits, V.bounded, ?_⟩
      · rw [ty]
        rcases same with same | chan
        · rw [same]; exact V.owns
        · exact Or.inr chan
      · rw [ty]; exact V.fixed
    · intro _ u _ hau hu eq
      exact hu.1 (I.uniq u hau hu.2 x act eq.symm).symm
  | borrow => exact I
  | @move ch x =>
    obtain ⟨_, _, xact, xuniq, _, _⟩ := C
    have dropI : Inv h (f.put x False False False) (s.set x ⟨0,0,0⟩) :=
      I.put False False False False.elim False.elim (fun h => h.elim) (fun h => h.elim)
    have absent : ∀ j, (f.put x False False False).active j →
        ((s.set x ⟨0,0,0⟩).reg j).id ≠ (s.reg x).id := by
      intro j hj
      by_cases e : j = x
      · subst j; simp [Flow.put] at hj
      · simp [Flow.put, e] at hj
        simp [State.set, e]
        intro eq
        exact e (I.uniq x xact xuniq j hj eq)
    have hcomm : ((s.mark (s.reg x).id .transit).set x ⟨0,0,0⟩) =
        ((s.set x ⟨0,0,0⟩).mark (s.reg x).id .transit) := rfl
    rw [hcomm]
    exact dropI.mark .transit absent
  | @transferOut x =>
    obtain ⟨xact, xuniq, _, _⟩ := C
    have dropI : Inv h (f.put x False False False) (s.set x ⟨0,0,0⟩) :=
      I.put False False False False.elim False.elim (fun h => h.elim) (fun h => h.elim)
    have absent : ∀ j, (f.put x False False False).active j →
        ((s.set x ⟨0,0,0⟩).reg j).id ≠ (s.reg x).id := by
      intro j hj
      by_cases e : j = x
      · subst j; simp [Flow.put] at hj
      · simp [Flow.put, e] at hj
        simp [State.set, e]
        intro eq
        exact e (I.uniq x xact xuniq j hj eq)
    have hcomm : ((s.mark (s.reg x).id .transit).set x ⟨0,0,0⟩) =
        ((s.set x ⟨0,0,0⟩).mark (s.reg x).id .transit) := rfl
    rw [hcomm]
    exact dropI.mark .transit absent
  | @recvMove ch dst v R =>
    have absent : ∀ j, f.active j → (s.reg j).id ≠ v.id := by
      intro j p eq
      have l := (I.root j p).live
      rw [eq, R.inTransit] at l
      contradiction
    apply (I.reserveTransfer R).put True False (dst.ty.kind ≠ .channel) (fun _ => R.valid) False.elim
    · intro _ _ j _ hj eq
      exact absent j hj eq
    · intro _ u _ hau _ eq
      exact absent u hau eq
  | drop =>
    exact I.put False False False False.elim False.elim (fun h => h.elim) (fun h => h.elim)
  | guard lo hi => exact I.learn C.2.1 ⟨lo,hi⟩
  | test hi => exact I.learn C.1.2.1 ⟨I.low _ C.2,hi⟩
  | @zero i =>
    have V := I.root _ C.1
    refine I.put (v := { s.reg i with word := 0 }) True True False
      (fun _ => ⟨V.positive, V.live, V.tag, V.owns, V.fits, V.bounded, V.fixed⟩)
      (fun _ => Int.le_refl 0)
      (fun _ h => h.elim) ?_
    intro _ u ne hau hu eq
    exact ne (I.uniq u hau hu i C.1 eq.symm).symm
  | @inc i =>
    have V := I.root _ C.1
    refine I.put (v := { s.reg i with word := nextWord (s.reg i).word }) True True False
      (fun _ => ⟨V.positive, V.live, V.tag, V.owns, V.fits, V.bounded, V.fixed⟩)
      (fun _ => (counter I C).2.1)
      (fun _ h => h.elim) ?_
    intro _ u ne hau hu eq
    exact ne (I.uniq u hau hu i C.1 eq.symm).symm
  | use | skip => exact I
  | @push x y room =>
    obtain ⟨act, buf, ty, owner⟩ := C
    dsimp [after]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl]
      apply I.put True False (f.unique x)
        (fun _ => resized (I.root _ act) buf ty owner room)
        False.elim
      · intro _ hu j ne hj eq
        exact ne (I.uniq x act hu j hj eq)
      · intro _ u ne hau hu eq
        exact ne (I.uniq u hau hu x act eq.symm).symm
    · rw [if_neg hxy]
      apply (I.unalias x).put True False False
        (fun _ => resized (I.root _ act) buf ty owner room)
        False.elim
        (fun _ h => h.elim)
      intro _ u _ hau hu eq
      exact hu.1 (I.uniq u hau hu.2 x act eq.symm).symm
  | @grow x y v A size =>
    obtain ⟨_, buf, ty, _⟩ := C
    have absent : ∀ j, f.active j → (s.reg j).id ≠ v.id := by
      intro j p eq
      have l := (I.root j p).live
      rw [eq, A.newId] at l
      contradiction
    refine (I.reserve A).put True False (y.ty.kind ≠ .channel) ?_ False.elim ?_ ?_
    · intro _
      apply resized A.valid (by rw [ty, buf]) rfl rfl
      rw [A.metadata]
      exact size
    · intro _ _ j _ hj eq
      exact absent j hj eq
    · intro _ u _ hau _ eq
      exact absent u hau eq
  | collect _ absent => exact I.mark .dead (fun j _ => absent j)

end Golemm
