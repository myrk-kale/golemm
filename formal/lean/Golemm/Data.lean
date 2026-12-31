import Golemm.Model

namespace Golemm

-- The raw input language deliberately admits references inside aggregates.
-- Data membership, rather than a convenient representation, excludes them.
inductive Raw where
  | atom (tag : Nat) (value : Int)
  | text (bytes : List UInt8)
  | pair (left right : Raw)
  | array (n : Nat) (item : Fin n → Raw)
  | ref (obj : Nat)

inductive Fits : Raw → DataTy → Prop where
  | atom : Fits (.atom tag x) (.atom tag)
  | text : Fits (.text bs) .text
  | pair : Fits x a → Fits y b → Fits (.pair x y) (.pair a b)
  | array {n : Nat} {xs : Fin n → Raw} {a} :
      (∀ i, Fits (xs i) a) → Fits (.array n xs) (.array n a)

inductive Contains (o : Nat) : Raw → Prop where
  | here : Contains o (.ref o)
  | left : Contains o x → Contains o (.pair x y)
  | right : Contains o y → Contains o (.pair x y)
  | item {n : Nat} {xs : Fin n → Raw} (i : Fin n) :
      Contains o (xs i) → Contains o (.array n xs)

theorem transport {x : Raw} {d : DataTy} (T : Fits x d) : ∀ o, ¬ Contains o x := by
  induction T with
  | atom | text => intro _ p; cases p
  | pair _ _ ih jh =>
    intro o p
    cases p with
    | left q => exact ih o q
    | right q => exact jh o q
  | array _ ih =>
    intro o p
    cases p with
    | item i q => exact ih i o q

-- A string header is copied. Only publication of its immutable backing
-- bytes needs ordering. Spawn and delivery are synchronization edges.
structure Stamp where
  thread : Nat
  clock : Nat

structure Publication where
  spawn : Stamp → Stamp → Prop
  message : Stamp → Stamp → Prop

inductive HB (p : Publication) : Stamp → Stamp → Prop where
  | localOrder {a b : Stamp} : a.thread = b.thread → a.clock < b.clock → HB p a b
  | spawn : p.spawn a b → HB p a b
  | message : p.message a b → HB p a b
  | trans : HB p a b → HB p b c → HB p a c

-- A holder exists at initialization or after copying an existing value.
inductive Holder (p : Publication) (birth : Stamp) : Stamp → Prop where
  | initial : Holder p birth birth
  | copy {a b : Stamp} : Holder p birth a → a.thread = b.thread →
      a.clock < b.clock → Holder p birth b
  | argument : Holder p birth a → p.spawn a b → Holder p birth b
  | receive : Holder p birth a → p.message a b → Holder p birth b

theorem publication {p : Publication} {birth a b : Stamp} (H : Holder p birth a)
    (same : a.thread = b.thread) (later : a.clock < b.clock) : HB p birth b := by
  have chain : ∀ {x}, Holder p birth x → ∀ {y}, HB p x y → HB p birth y := by
    intro x own
    induction own with
    | initial => exact fun h => h
    | copy _ eq lt ih => exact fun h => ih (.trans (.localOrder eq lt) h)
    | argument _ edge ih => exact fun h => ih (.trans (.spawn edge) h)
    | receive _ edge ih => exact fun h => ih (.trans (.message edge) h)
  exact chain H (.localOrder same later)

end Golemm

namespace Golemm

-- The only field updates of a product replace a typed subtree. This
-- relation has no type premise and permits malformed replacement values.
inductive Replace (v : Raw) : Raw → Path → Raw → Prop where
  | root : Replace v x [] v
  | left : Replace v x p x' → Replace v (.pair x y) (false :: p) (.pair x' y)
  | right : Replace v y p y' → Replace v (.pair x y) (true :: p) (.pair x y')

theorem writePreserves {x v z : Raw} {t d : DataTy} {p : Path}
    (old : Fits x t) (value : Fits v d) (path : selectField t p = some d)
    (update : Replace v x p z) : Fits z t := by
  induction update generalizing t with
  | root =>
    simp [selectField] at path
    exact path.symm ▸ value
  | left _ ih =>
    cases old with
    | pair a b => exact .pair (ih a (by simpa [selectField] using path)) b
  | right _ ih =>
    cases old with
    | pair a b => exact .pair a (ih b (by simpa [selectField] using path))

-- A chronological slice of the operations of one channel. Enqueue and
-- dequeue can be adjacent for an unbuffered rendezvous. The queue itself
-- carries raw, untyped values. Only the sender has a typing obligation.
inductive Exchange (d : DataTy) : List Raw → List Raw → Prop where
  | empty : Exchange d [] []
  | send {q received x} : Exchange d q received → Fits x d →
      Exchange d (q ++ [x]) received
  | receive {q received x} : Exchange d (x :: q) received →
      Exchange d q (x :: received)

theorem delivered {d : DataTy} {q received : List Raw} (e : Exchange d q received) :
    (∀ x ∈ q, Fits x d) ∧ (∀ x ∈ received, Fits x d) := by
  induction e with
  | empty => simp
  | send _ v ih =>
    refine ⟨?_,ih.2⟩
    intro x mem
    rcases List.mem_append.mp mem with left | right
    · exact ih.1 _ left
    · simp only [List.mem_singleton] at right
      exact right.symm ▸ v
  | receive _ ih =>
    refine ⟨fun x hx => ih.1 x (List.mem_cons_of_mem _ hx),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact ih.1 _ (List.mem_cons_self ..)
    · exact ih.2 x rest

theorem noMessageReference {d : DataTy} {q received : List Raw} (e : Exchange d q received)
    {x : Raw} (hx : x ∈ received) : ∀ o, ¬ Contains o x :=
  transport ((delivered e).2 x hx)

end Golemm
