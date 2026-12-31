import Golemm.Model

namespace Golemm

structure Valid (h : Heap) (s : State) (k : Reg) (v : Value) : Prop where
  positive : 0 < v.id
  live : s.life v.id = .live
  tag : (h v.id).ty = k.ty
  owns : (h v.id).owner = k.thread ∨ k.ty.kind = .channel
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

variable {h : Heap} {f r : Flow} {s t : State} {k a i : Reg} {v : Value}

theorem start (h : Heap) : Inv h empty initial :=
  ⟨fun _ p => p.elim, fun _ _ p => p.elim, fun _ p => p.elim, fun _ p => p.elim⟩

theorem Inv.weaken (I : Inv h f s) (w : f.Weakens r) : Inv h r s :=
  ⟨fun j p => I.root j (w.1 j p), fun j b p => I.bounds j b (w.2.1 j b p),
   fun j p => I.low j (w.2.2.1 j p), fun j p => I.ltMax j (w.2.2.2 j p)⟩

theorem Inv.put (I : Inv h f s) (alive low : Prop)
    (A : alive → Valid h s k v) (L : low → 0 ≤ v.word) :
    Inv h (f.put k alive low) (s.set k v) := by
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

theorem Inv.mark (I : Inv h f s) {o : Nat} (l : Life)
    (absent : ∀ j, f.active j → (s.reg j).id ≠ o) :
    Inv h f (s.mark o l) := by
  refine ⟨?_, I.bounds, I.low, I.ltMax⟩
  intro j p
  have V := I.root j p
  exact { V with live := by simp [State.mark, absent j p, V.live] }

theorem Inv.reserve (I : Inv h f s) (A : Alloc h s k v) :
    Inv h f (s.mark v.id .live) := by
  apply I.mark
  intro j p eq
  have l := (I.root j p).live
  rw [eq, A.newId] at l
  contradiction

theorem Inv.learn (I : Inv h f s) (active : f.active a) (p : Range s i a) :
    Inv h (f.learn i a) s := by
  refine ⟨I.root, ?_, I.low, ?_⟩
  · rintro j b (⟨rfl, rfl⟩ | old)
    · exact p
    · exact I.bounds _ _ old
  · rintro j (rfl | old)
    · have V := I.root a active
      have le := Nat.le_trans V.fits V.bounded
      have lt := p.2
      omega
    · exact I.ltMax _ old

theorem Alloc.valid (A : Alloc h s k v) : Valid h (s.mark v.id .live) k v :=
  ⟨A.positive, by simp [State.mark], by rw [A.metadata],
   Or.inl (by rw [A.metadata]), by simp [A.metadata],
   by simpa [A.metadata] using A.bounded, A.size⟩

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
  | fresh A => exact (I.reserve A).put True False (fun _ => A.valid) False.elim
  | alias =>
    obtain ⟨act, ty, _, same⟩ := C
    have V := I.root _ act
    apply I.put True False _ False.elim
    intro _
    refine ⟨V.positive, V.live, V.tag.trans ty.symm, ?_, V.fits, V.bounded, ?_⟩
    · rw [ty]
      rcases same with same | chan
      · rw [same]; exact V.owns
      · exact Or.inr chan
    · rw [ty]; exact V.fixed
  | drop => exact I.put False False False.elim False.elim
  | guard lo hi => exact I.learn C.2.1 ⟨lo,hi⟩
  | test hi => exact I.learn C.1.2.1 ⟨I.low _ C.2,hi⟩
  | zero =>
    have V := I.root _ C.1
    exact I.put True True (fun _ => ⟨V.positive,V.live,V.tag,V.owns,V.fits,V.bounded,V.fixed⟩)
      (fun _ => Int.le_refl 0)
  | inc =>
    have V := I.root _ C.1
    exact I.put True True (fun _ => ⟨V.positive,V.live,V.tag,V.owns,V.fits,V.bounded,V.fixed⟩)
      (fun _ => (counter I C).2.1)
  | use | skip => exact I
  | push room =>
    obtain ⟨act, buf, ty, owner⟩ := C
    exact I.put True False (fun _ => resized (I.root _ act) buf ty owner room) False.elim
  | grow A size =>
    obtain ⟨_, buf, ty, _⟩ := C
    apply (I.reserve A).put True False _ False.elim
    intro _
    apply resized A.valid (by rw [ty, buf]) rfl rfl
    rw [A.metadata]
    exact size
  | collect _ absent => exact I.mark .dead (fun j _ => absent j)

end Golemm
