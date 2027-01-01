import Std

namespace Golemm

def maxInt : Nat := 9223372036854775807

-- Structs are folded into products. Nominal tags distinguish scalar types.
inductive DataTy where
  | atom (tag : Nat)
  | text
  | array (length : Nat) (elem : DataTy)
  | pair (left right : DataTy)
  deriving DecidableEq, Repr

inductive Kind where
  | integer | local | array (n : Nat) | text | cell | buffer | dict (keyTag : Nat) | channel
  deriving DecidableEq, Repr

structure Ty where
  kind : Kind
  elem : DataTy
  deriving DecidableEq, Repr

-- Register names are unique per activation and include temporaries.
structure Reg where
  thread : Nat
  name : Nat
  ty : Ty
  deriving DecidableEq, Repr

abbrev Path := List Bool

def selectField (d : DataTy) : Path → Option DataTy
  | [] => some d
  | b :: bs => match d with
    | .pair l r => selectField (if b then r else l) bs
    | _ => none

inductive Mode where
  | direct
  | index (i : Reg)
  | constant (n : Nat)
  | lookup (keyTag : Nat)
  | sync
  deriving DecidableEq, Repr

structure Use where
  base : Reg
  mode : Mode
  path : Path
  target : DataTy
  write : Bool
  deriving DecidableEq, Repr

inductive Op where
  | fresh (k : Reg)
  | alias (src dst : Reg)
  | borrow (x : Reg)
  | move (ch src : Reg)
  | transferOut (src : Reg)
  | recvMove (ch dst : Reg)
  | drop (k : Reg)
  | guard (i a : Reg)
  | zero (i : Reg)
  | test (i a : Reg)
  | inc (i : Reg)
  | use (u : Use)
  | push (src dst : Reg)
  | grow (src dst : Reg)
  | collect (o : Nat)
  | skip
  deriving DecidableEq, Repr

structure Flow where
  active : Reg → Prop
  fact : Reg → Reg → Prop
  nonneg : Reg → Prop
  room : Reg → Prop
  unique : Reg → Prop

def empty : Flow :=
  ⟨fun _ => False, fun _ _ => False, fun _ => False, fun _ => False, fun _ => False⟩

def Flow.put (f : Flow) (k : Reg) (alive : Prop) (low : Prop := False) (uniq : Prop := False) : Flow where
  active j := if j = k then alive else f.active j
  fact i a := i ≠ k ∧ a ≠ k ∧ f.fact i a
  nonneg j := if j = k then low else f.nonneg j
  room j := j ≠ k ∧ f.room j
  unique j := if j = k then uniq else f.unique j

def Flow.unalias (f : Flow) (x : Reg) : Flow :=
  { f with unique := fun j => j ≠ x ∧ f.unique j }

def Flow.learn (f : Flow) (i a : Reg) : Flow :=
  { f with fact := fun j b => (j = i ∧ b = a) ∨ f.fact j b,
           room := fun j => j = i ∨ f.room j }

def after (f : Flow) : Op → Flow
  | .fresh k => f.put k True False (k.ty.kind ≠ .channel)
  | .alias x y => (f.unalias x).put y True False False
  | .borrow _ => f
  | .move _ x | .transferOut x => f.put x False False False
  | .recvMove _ dst => f.put dst True False (dst.ty.kind ≠ .channel)
  | .drop k => f.put k False False False
  | .guard i a | .test i a => f.learn i a
  | .zero i | .inc i => f.put i True True False
  | .push x y =>
      if x = y then f.put y True False (f.unique x)
      else (f.unalias x).put y True False False
  | .grow _ y => f.put y True False (y.ty.kind ≠ .channel)
  | _ => f

def Flow.Weakens (f r : Flow) : Prop :=
  (∀ k, r.active k → f.active k) ∧ (∀ i a, r.fact i a → f.fact i a) ∧
  (∀ i, r.nonneg i → f.nonneg i) ∧ (∀ i, r.room i → f.room i) ∧
  (∀ k, r.unique k → f.unique k)

def sequence (k : Kind) : Prop :=
  k = .buffer ∨ k = .text ∨ ∃ n, k = .array n

def usable (f : Flow) (i a : Reg) : Prop :=
  f.active i ∧ f.active a ∧ i.ty.kind = .integer ∧ i.thread = a.thread ∧ sequence a.ty.kind

def shareable (k : Kind) : Prop :=
  k = .cell ∨ k = .buffer ∨ (∃ key, k = .dict key) ∨ k = .channel

def privateBuffer (f : Flow) (x y : Reg) : Prop :=
  f.active x ∧ x.ty.kind = .buffer ∧ y.ty = x.ty ∧ y.thread = x.thread

def allowed (f : Flow) (u : Use) : Prop :=
  f.active u.base ∧ selectField u.base.ty.elem u.path = some u.target ∧
  (u.base.ty.kind = .text → u.write = false) ∧
  match u.mode with
  | .direct => u.base.ty.kind = .cell ∨ u.base.ty.kind = .local ∨
               (u.base.ty.kind = .integer ∧ u.write = false)
  | .index i => usable f i u.base ∧ f.fact i u.base
  | .constant j => ∃ n, u.base.ty.kind = .array n ∧ j < n
  | .lookup key => u.base.ty.kind = .dict key
  | .sync => u.base.ty.kind = .channel ∧ u.path = []

def check (f : Flow) : Op → Prop
  | .alias x y => f.active x ∧ y.ty = x.ty ∧ shareable x.ty.kind ∧
                   (y.thread = x.thread ∨ x.ty.kind = .channel)
  | .borrow x => f.active x ∧ shareable x.ty.kind
  | .move ch x => f.active ch ∧ ch.ty.kind = .channel ∧ f.active x ∧ f.unique x ∧
                   shareable x.ty.kind ∧ x.ty.kind ≠ .channel
  | .transferOut x => f.active x ∧ f.unique x ∧ shareable x.ty.kind ∧ x.ty.kind ≠ .channel
  | .recvMove ch dst => f.active ch ∧ ch.ty.kind = .channel ∧
                        shareable dst.ty.kind ∧ dst.ty.kind ≠ .channel
  | .guard i a => usable f i a
  | .test i a => usable f i a ∧ f.nonneg i
  | .zero i => f.active i ∧ i.ty.kind = .integer
  | .inc i => f.active i ∧ i.ty.kind = .integer ∧ f.nonneg i ∧ f.room i
  | .use u => allowed f u
  | .push x y | .grow x y => privateBuffer f x y
  | _ => True

-- The allocation table is a ghost parameter fixed for a trace. It records
-- immutable metadata of each allocation, including those yet to be issued.
structure Info where
  owner : Nat
  ty : Ty
  extent : Nat
  deriving Repr

abbrev Heap := Nat → Info

inductive Life where
  | unused | live | transit | dead
  deriving DecidableEq, Repr

structure Value where
  id : Nat
  len : Nat
  word : Int
  deriving Repr

structure State where
  life : Nat → Life
  owner : Nat → Nat
  reg : Reg → Value

def initial : State := ⟨fun _ => .unused, fun _ => 0, fun _ => ⟨0, 0, 0⟩⟩

def State.set (s : State) (k : Reg) (v : Value) : State :=
  { s with reg := fun j => if j = k then v else s.reg j }

def State.mark (s : State) (o : Nat) (l : Life) : State :=
  { s with life := fun p => if p = o then l else s.life p }

def State.own (s : State) (o : Nat) (th : Nat) : State :=
  { s with owner := fun p => if p = o then th else s.owner p }

def fixedSize (t : Kind) (n : Nat) : Prop :=
  (∀ m, t = .array m → n = m) ∧
  (t = .integer ∨ t = .cell ∨ t = .local → n = 1)

structure Alloc (h : Heap) (s : State) (k : Reg) (v : Value) : Prop where
  newId : s.life v.id = .unused
  positive : 0 < v.id
  metadata : h v.id = ⟨k.thread, k.ty, v.len⟩
  size : fixedSize k.ty.kind v.len
  bounded : v.len ≤ maxInt

structure RecvTransfer (h : Heap) (s : State) (k : Reg) (v : Value) : Prop where
  inTransit : s.life v.id = .transit
  positive : 0 < v.id
  metadata : (h v.id).ty = k.ty
  fits : v.len ≤ (h v.id).extent
  bounded : (h v.id).extent ≤ maxInt
  size : fixedSize k.ty.kind v.len

def install (s : State) (k : Reg) (v : Value) : State :=
  ((s.mark v.id .live).own v.id k.thread).set k v

def nextWord (w : Int) : Int :=
  if w = (maxInt : Int) then -9223372036854775808 else w + 1

-- Dynamic semantics. A use has no bounds, permission, type or lifetime
-- premise. In particular a bad use in an unchecked program can execute.
inductive Step (h : Heap) : State → Op → State → Prop where
  | fresh {s k v} : Alloc h s k v → Step h s (.fresh k) (install s k v)
  | alias {s x y} : Step h s (.alias x y) (s.set y (s.reg x))
  | borrow {s x} : Step h s (.borrow x) s
  | move {s ch x} : Step h s (.move ch x) ((s.mark (s.reg x).id .transit).set x ⟨0,0,0⟩)
  | transferOut {s x} : Step h s (.transferOut x) ((s.mark (s.reg x).id .transit).set x ⟨0,0,0⟩)
  | recvMove {s ch dst v} : RecvTransfer h s dst v → Step h s (.recvMove ch dst) (install s dst v)
  | drop {s k} : Step h s (.drop k) (s.set k ⟨0,0,0⟩)
  | guard {s i a} : 0 ≤ (s.reg i).word → (s.reg i).word < ((s.reg a).len : Int) →
      Step h s (.guard i a) s
  | zero {s i} : Step h s (.zero i) (s.set i { s.reg i with word := 0 })
  | test {s i a} : (s.reg i).word < ((s.reg a).len : Int) → Step h s (.test i a) s
  | inc {s i} : Step h s (.inc i) (s.set i { s.reg i with word := nextWord (s.reg i).word })
  | use {s u} : Step h s (.use u) s
  | push {s x y} : (s.reg x).len < (h (s.reg x).id).extent →
      Step h s (.push x y) (s.set y { s.reg x with len := (s.reg x).len + 1 })
  | grow {s x y v} : Alloc h s y v → (s.reg x).len < v.len →
      Step h s (.grow x y)
        (((s.mark v.id .live).own v.id y.thread).set y {v with len := (s.reg x).len + 1})
  | collect {s o} : s.life o = .live → (∀ k, (s.reg k).id ≠ o) →
      Step h s (.collect o) (s.mark o .dead)
  | skip {s} : Step h s .skip s

end Golemm
