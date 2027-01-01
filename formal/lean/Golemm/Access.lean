import Golemm.Preservation

namespace Golemm

-- A semantic field derivation is independent of the static selector.
inductive Field : DataTy → Path → DataTy → Prop where
  | root : Field d [] d
  | left : Field l p d → Field (.pair l r) (false :: p) d
  | right : Field r p d → Field (.pair l r) (true :: p) d

theorem selector {x y : DataTy} {p : Path} (ok : selectField x p = some y) :
    Field x p y := by
  induction p generalizing x with
  | nil => simp [selectField] at ok; subst x; exact .root
  | cons b p ih =>
    cases x <;> simp [selectField] at ok
    cases b
    · exact .left (ih ok)
    · exact .right (ih ok)

def Inside (v : Value) (m : Info) (n : Int) : Prop :=
  0 ≤ n ∧ n < (v.len : Int) ∧ n < (m.extent : Int)

def InLayout (s : State) (v : Value) (m : Info) (mode : Mode) : Prop :=
  match mode with
  | .direct => Inside v m 0
  | .index i => Inside v m (s.reg i).word
  | .constant j => Inside v m j
  | .lookup key => m.ty.kind = .dict key
  | .sync => m.ty.kind = .channel

def Permission (s : State) (m : Info) (o : Nat) (thread : Nat) (sync : Bool) : Prop :=
  if sync then m.ty.kind = .channel else s.owner o = thread ∧ m.ty.kind ≠ .channel

structure AccessOK (h : Heap) (s : State) (u : Use) : Prop where
  base : Valid h s u.base (s.reg u.base)
  field : Field (h (s.reg u.base).id).ty.elem u.path u.target
  layout : InLayout s (s.reg u.base) (h (s.reg u.base).id) u.mode
  permission : Permission s (h (s.reg u.base).id) (s.reg u.base).id u.base.thread (decide (u.mode = .sync))
  immutable : (h (s.reg u.base).id).ty.kind = .text → u.write = false

variable {h : Heap} {s t : State} {f : Flow} {u : Use} {x y : Reg}

theorem Valid.privateAccess {k : Reg} {v : Value} (V : Valid h s k v)
    (ne : k.ty.kind ≠ .channel) : Permission s (h v.id) v.id k.thread false :=
  ⟨V.owns.resolve_right ne, by rw [V.tag]; exact ne⟩

theorem Valid.anyAccess {k : Reg} {v : Value} (V : Valid h s k v) :
    Permission s (h v.id) v.id k.thread (decide (k.ty.kind = .channel)) := by
  by_cases hc : k.ty.kind = .channel
  · simp [Permission, hc, V.tag]
  · simp [Permission, hc]
    exact ⟨V.owns.resolve_right hc, by rw [V.tag]; exact hc⟩

theorem access (I : Inv h f s) (C : allowed f u) : AccessOK h s u := by
  obtain ⟨active, path, text, mode⟩ := C
  have V := I.root _ active
  have fits := V.fits
  refine ⟨V, by rw [V.tag]; exact selector path, ?_, ?_, by rw [V.tag]; exact text⟩
  · cases e : u.mode <;> rw [e] at mode <;> simp only [InLayout] at *
    · have len := V.fixed.2 (by
        rcases mode with cell | loc | ⟨num, _⟩
        · exact Or.inr (Or.inl cell)
        · exact Or.inr (Or.inr loc)
        · exact Or.inl num)
      unfold Inside
      omega
    · obtain ⟨lo,hi⟩ := I.bounds _ _ mode.2
      unfold Inside
      omega
    · obtain ⟨n, eq, lt⟩ := mode
      have len := V.fixed.1 n eq
      unfold Inside
      omega
    · rw [V.tag]; exact mode
    · rw [V.tag]; exact mode.1
  · cases e : u.mode <;> rw [e] at mode <;> simp only [reduceCtorEq, decide_eq_false_iff_not.mpr, decide_eq_true_eq,
      not_false_eq_true, eq_self] at *
    · apply V.privateAccess
      rcases mode with cell | loc | ⟨num, _⟩
      · simp [cell]
      · simp [loc]
      · simp [num]
    · apply V.privateAccess
      rcases mode.1.2.2.2.2 with buf | str | ⟨n,arr⟩
      · simp [buf]
      · simp [str]
      · simp [arr]
    · obtain ⟨_, eq, _⟩ := mode
      exact V.privateAccess (by simp [eq])
    · exact V.privateAccess (by simp [mode])
    · change (h _).ty.kind = .channel
      rw [V.tag]; exact mode.1

-- append writes at old.len. Growth also reads and writes the old prefix.
structure AppendOK (h : Heap) (s t : State) (x y : Reg) : Prop where
  source : Valid h s x (s.reg x)
  dest : Valid h t y (t.reg y)
  srcPrivate : Permission s (h (s.reg x).id) (s.reg x).id x.thread false
  dstPrivate : Permission t (h (t.reg y).id) (t.reg y).id x.thread false
  sameType : (h (s.reg x).id).ty = (h (t.reg y).id).ty
  last : Inside (t.reg y) (h (t.reg y).id) (s.reg x).len
  copied : ∀ j : Nat, j < (s.reg x).len →
    Inside (s.reg x) (h (s.reg x).id) j ∧ Inside (t.reg y) (h (t.reg y).id) j

theorem appendOK (I : Inv h f s) (C : privateBuffer f x y)
    (V : Valid h t y (t.reg y)) (len : (t.reg y).len = (s.reg x).len + 1) :
    AppendOK h s t x y := by
  obtain ⟨active, buf, ty, owner⟩ := C
  have U := I.root _ active
  have a := U.fits
  have b := V.fits
  refine ⟨U, V, U.privateAccess (by simp [buf]), ?_, ?_, ?_, ?_⟩
  · rw [← owner]
    exact V.privateAccess (by simp [ty, buf])
  · rw [V.tag, U.tag, ty]
  · unfold Inside
    omega
  · intro j lt
    unfold Inside
    omega

def Legal (h : Heap) (s : State) (op : Op) (t : State) : Prop :=
  match op with
  | .use request => AccessOK h s request
  | .push a b | .grow a b => AppendOK h s t a b
  | .inc i => (t.reg i).word = (s.reg i).word + 1 ∧
               0 ≤ (t.reg i).word ∧ (t.reg i).word ≤ (maxInt : Int)
  | .alias a b => Valid h s a (s.reg a) ∧ Valid h t b (t.reg b) ∧
                   (a.thread ≠ b.thread → a.ty.kind = .channel)
  | .borrow a => Valid h s a (s.reg a)
  | .move ch a => Valid h s ch (s.reg ch) ∧ ch.ty.kind = .channel ∧
                  Valid h s a (s.reg a) ∧ a.ty.kind ≠ .channel
  | .transferOut a => Valid h s a (s.reg a) ∧ a.ty.kind ≠ .channel
  | .recvMove ch dst => Valid h s ch (s.reg ch) ∧ ch.ty.kind = .channel ∧
                        Valid h t dst (t.reg dst) ∧ dst.ty.kind ≠ .channel
  | .fresh a => Valid h t a (t.reg a)
  | .collect o => s.life o = .live ∧ (∀ k, (s.reg k).id ≠ o)
  | .guard i a | .test i a => Range s i a
  | _ => True

theorem legal {op : Op} (I : Inv h f s) (C : check f op) (D : Step h s op t) :
    Legal h s op t := by
  have J := preserve I C D
  cases D with
  | fresh => exact J.root _ (by simp [after, Flow.put])
  | alias =>
    exact ⟨I.root _ C.1, J.root _ (by simp [after, Flow.put]),
      fun ne => C.2.2.2.resolve_left (Ne.symm ne)⟩
  | borrow => exact I.root _ C.1
  | move => exact ⟨I.root _ C.1, C.2.1, I.root _ C.2.2.1, C.2.2.2.2.2⟩
  | transferOut => exact ⟨I.root _ C.1, C.2.2.2⟩
  | recvMove =>
    exact ⟨I.root _ C.1, C.2.1, J.root _ (by simp [after, Flow.put]), C.2.2.2⟩
  | guard lo hi => exact ⟨lo,hi⟩
  | test hi => exact ⟨I.low _ C.2,hi⟩
  | inc => simpa [Legal, State.set] using counter I C
  | use => exact access I C
  | @push a b _ =>
    apply appendOK I C
    · have hact : (after f (.push a b)).active b := by
        dsimp [after]
        split <;> simp [Flow.put]
      exact J.root _ hact
    · simp [State.set]
  | grow =>
    apply appendOK I C
    · exact J.root _ (by simp [after, Flow.put])
    · simp [State.set]
  | collect a b => exact ⟨a,b⟩
  | skip | zero | drop => trivial

end Golemm
