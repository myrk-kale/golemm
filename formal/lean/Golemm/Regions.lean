import Golemm.Model
namespace Golemm

abbrev Region := Reg → Prop

def Apart (L R : Region) : Prop := ∀ i j, L i → R j → i.thread ≠ j.thread

def Within (f : Flow) (L : Region) : Prop :=
  (∀ k, f.active k → L k) ∧ (∀ i a, f.fact i a → L i ∧ L a) ∧
  (∀ k, f.nonneg k → L k) ∧ (∀ k, f.room k → L k)

def Writes (L : Region) : Op → Prop
  | .fresh k | .alias _ k | .drop k | .push _ k | .grow _ k
  | .zero k | .inc k => L k
  | .guard i a | .test i a => L i ∧ L a
  | _ => True

def join (f g : Flow) : Flow where
  active k := f.active k ∨ g.active k
  fact i a := f.fact i a ∨ g.fact i a
  nonneg k := f.nonneg k ∨ g.nonneg k
  room k := f.room k ∨ g.room k

variable {f g r : Flow} {L R S : Region} {op : Op}

theorem reflFlow (f : Flow) : f.Weakens f :=
  ⟨fun _ h => h,fun _ _ h => h,fun _ h => h,fun _ h => h⟩

theorem Flow.Weakens.trans (a : f.Weakens g) (b : g.Weakens r) : f.Weakens r :=
  ⟨fun k p => a.1 k (b.1 k p), fun i j p => a.2.1 i j (b.2.1 i j p),
   fun k p => a.2.2.1 k (b.2.2.1 k p), fun k p => a.2.2.2 k (b.2.2.2 k p)⟩

theorem Flow.Weakens.both (a : f.Weakens g) (b : f.Weakens r) :
    f.Weakens (join g r) := by
  unfold Flow.Weakens join at *
  exact ⟨fun k p => p.elim (a.1 k) (b.1 k), fun i j p => p.elim (a.2.1 i j) (b.2.1 i j),
         fun k p => p.elim (a.2.2.1 k) (b.2.2.1 k),fun k p => p.elim (a.2.2.2 k) (b.2.2.2 k)⟩

theorem leftFlow (f g : Flow) : (join f g).Weakens f :=
  ⟨fun _ => Or.inl,fun _ _ => Or.inl,fun _ => Or.inl,fun _ => Or.inl⟩

theorem rightFlow (f g : Flow) : (join f g).Weakens g :=
  ⟨fun _ => Or.inr,fun _ _ => Or.inr,fun _ => Or.inr,fun _ => Or.inr⟩

theorem Written (a : ∀ k, L k → S k) (w : Writes L op) : Writes S op := by
  cases op <;> simp only [Writes] at * <;> first
    | trivial
    | exact a _ w
    | exact ⟨a _ w.1, a _ w.2⟩

theorem Within.keep (a : Within f L) (w : f.Weakens g) : Within g L :=
  ⟨fun k p => a.1 k (w.1 k p), fun i j p => a.2.1 i j (w.2.1 i j p),
   fun k p => a.2.2.1 k (w.2.2.1 k p), fun k p => a.2.2.2 k (w.2.2.2 k p)⟩

theorem Within.both (a : Within f L) (b : Within g R)
    (l : ∀ k, L k → S k) (r : ∀ k, R k → S k) : Within (join f g) S := by
  constructor
  · intro k p
    exact p.elim (fun x => l k (a.1 k x)) (fun x => r k (b.1 k x))
  refine ⟨?_,?_,?_⟩
  · rintro i j (p|p)
    · exact ⟨l _ (a.2.1 i j p).1,l _ (a.2.1 i j p).2⟩
    · exact ⟨r _ (b.2.1 i j p).1,r _ (b.2.1 i j p).2⟩
  · intro k p
    exact p.elim (fun x => l k (a.2.2.1 k x)) (fun x => r k (b.2.2.1 k x))
  · intro k p
    exact p.elim (fun x => l k (a.2.2.2 k x)) (fun x => r k (b.2.2.2 k x))

theorem Within.put (a : Within f L) (k : Reg) (w : L k) (p q : Prop) :
    Within (f.put k p q) L := by
  refine ⟨?_,fun i j e => a.2.1 i j e.2.2,?_,fun i e => a.2.2.2 i e.2⟩
  · intro i e
    by_cases h : i = k
    · exact h.symm ▸ w
    · exact a.1 i (by simpa [Flow.put,h] using e)
  · intro i e
    by_cases h : i = k
    · exact h.symm ▸ w
    · exact a.2.2.1 i (by simpa [Flow.put,h] using e)

theorem Within.learn (a : Within f L) (i j : Reg) (w : L i ∧ L j) :
    Within (f.learn i j) L := by
  refine ⟨a.1,?_,a.2.2.1,?_⟩
  · rintro x y (⟨rfl,rfl⟩ | old)
    · exact w
    · exact a.2.1 _ _ old
  · rintro x (rfl | old)
    · exact w.1
    · exact a.2.2.2 _ old

theorem Within.after (a : Within f L) (w : Writes L op) : Within (after f op) L := by
  cases op <;> first | exact a | exact a.put _ w _ _ | exact a.learn _ _ w

theorem weakenPut (w : f.Weakens g) (k : Reg) (p q : Prop) :
    (f.put k p q).Weakens (g.put k p q) := by
  refine ⟨?_,?_,?_,fun i e => ⟨e.1,w.2.2.2 i e.2⟩⟩
  · intro i e
    by_cases h : i = k
    · simpa [Flow.put,h] using e
    · simp [Flow.put,h] at e ⊢
      exact w.1 i e
  · exact fun i j e => ⟨e.1,e.2.1,w.2.1 i j e.2.2⟩
  · intro i e
    by_cases h : i = k
    · simpa [Flow.put,h] using e
    · simp [Flow.put,h] at e ⊢
      exact w.2.2.1 i e

theorem weakenLearn (w : f.Weakens g) (i a : Reg) :
    (f.learn i a).Weakens (g.learn i a) :=
  ⟨w.1,fun j b p => Or.imp id (w.2.1 j b) p,w.2.2.1,fun j p => Or.imp id (w.2.2.2 j) p⟩

theorem advance (w : f.Weakens g) (op : Op) : (after f op).Weakens (after g op) := by
  cases op <;> first | exact w | exact weakenPut w _ _ _ | exact weakenLearn w _ _

theorem keepOther (w : f.Weakens g) (b : Within g R) (sep : Apart L R)
    (k : Reg) (own : L k) (p q : Prop) : (f.put k p q).Weakens g := by
  have ne : ∀ i, R i → i ≠ k := by
    rintro i r rfl
    exact sep _ _ own r rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro i e
    simpa [Flow.put,ne i (b.1 i e)] using w.1 i e
  · intro i j e
    exact ⟨ne i (b.2.1 i j e).1,ne j (b.2.1 i j e).2,w.2.1 i j e⟩
  · intro i e
    simpa [Flow.put,ne i (b.2.2.1 i e)] using w.2.2.1 i e
  · exact fun i e => ⟨ne i (b.2.2.2 i e),w.2.2.2 i e⟩

theorem frameRule (w : f.Weakens g) (b : Within g R) (sep : Apart L R)
    (own : Writes L op) : (after f op).Weakens g := by
  cases op <;> first
    | exact w
    | exact keepOther w b sep _ own _ _
    | exact ⟨w.1,fun i j p => Or.inr (w.2.1 i j p),w.2.2.1,fun i p => Or.inr (w.2.2.2 i p)⟩

theorem checkMore (w : f.Weakens g) (C : check g op) : check f op := by
  have useMore : ∀ i a, usable g i a → usable f i a :=
    fun i a p => ⟨w.1 i p.1,w.1 a p.2.1,p.2.2⟩
  cases op with
  | guard => exact useMore _ _ C
  | test => exact ⟨useMore _ _ C.1,w.2.2.1 _ C.2⟩
  | inc => exact ⟨w.1 _ C.1,C.2.1,w.2.2.1 _ C.2.2.1,w.2.2.2 _ C.2.2.2⟩
  | alias | zero | grow | push => exact ⟨w.1 _ C.1,C.2⟩
  | use u =>
    obtain ⟨act, path, str, mode⟩ := C
    refine ⟨w.1 _ act,path,str,?_⟩
    cases e : u.mode <;> rw [e] at mode <;> first
      | exact mode
      | exact ⟨useMore _ _ mode.1,w.2.1 _ _ mode.2⟩
  | _ => trivial

end Golemm
