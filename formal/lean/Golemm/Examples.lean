import Golemm.Control
import Golemm.Data

namespace Golemm.Examples

def whole : Region := fun _ => True
def scope (i : Nat) : Region := fun k => k.thread = i
def noCalls : Functions := fun _ => ⟨whole, empty, empty, .done⟩
theorem checkedBodies : Bodies noCalls := fun _ => .done

def intTy : DataTy := .atom 0
def x : Reg := ⟨0, 1, ⟨.buffer, intTy⟩⟩
def i : Reg := ⟨0, 2, ⟨.integer, intTy⟩⟩
def accessX : Use := ⟨x, .index i, [], intTy, true⟩
def setup : Flow := after (after empty (.fresh x)) (.fresh i)
def guarded : Flow := after setup (.guard i x)

theorem validIndex : check guarded (.use accessX) := by
  simp [check, allowed, guarded, accessX, setup, after, Flow.learn, Flow.put, usable,
        selectField, x, i, sequence]

theorem replaceHeader : ¬ check (after guarded (.fresh x)) (.use accessX) := by
  intro ok
  exact ok.2.2.2.2.2.1 rfl

theorem replaceIndex : ¬ check (after guarded (.fresh i)) (.use accessX) := by
  intro ok
  exact ok.2.2.2.2.1 rfl

theorem noPrivateTransfer : ¬ check setup (.alias x { x with thread := 1 }) := by
  intro ok
  have h := ok.2.2.2
  simp [x] at h

theorem noHiddenRef (o : Nat) (d : DataTy) :
    ¬ Fits (.pair (.text []) (.ref o)) d :=
  fun h => transport h o (.right .here)

def ch (n : Nat) : Reg := ⟨n, 0, ⟨.channel, intTy⟩⟩
def syncOp (n : Nat) (w : Bool) : Op := .use ⟨ch n, .sync, [], intTy, w⟩
def waitFlow (n : Nat) : Flow := empty.put (ch n) True

theorem inScope (n : Nat) : Within (waitFlow n) (scope n) := by
  simp [Within, waitFlow, Flow.put, empty, scope, ch]

theorem endpoint (n : Nat) (w : Bool) :
    Typed noCalls (scope n) (waitFlow n) (.atom (syncOp n w)) (waitFlow n) := by
  apply Typed.atom
  · trivial
  · simp [syncOp, check, allowed, waitFlow, Flow.put, ch, selectField]

def concurrent : Code :=
  .seq (.atom (.fresh (ch 0)))
    (.seq (.atom (.alias (ch 0) (ch 1)))
       (.parallel (.atom (syncOp 0 true)) (.atom (syncOp 1 false))))

theorem concurrentChecked : Typed noCalls whole empty concurrent empty := by
  apply Typed.seq (Typed.atom (S := whole) (op := .fresh (ch 0)) trivial trivial)
  apply Typed.seq (Typed.atom (S := whole) (op := .alias (ch 0) (ch 1)) ⟨trivial, trivial⟩
    (by simp [check, after, Flow.put, ch, shareable]))
  refine Typed.weaken ?_ (.parallel (fun _ _ => trivial) (fun _ _ => trivial)
    ?_ (inScope 0) (inScope 1) (endpoint 0 true) (endpoint 1 false)) (reflFlow _)
  · simp [Flow.Weakens, after, Flow.put, Flow.unalias, join, waitFlow, empty, ch]
  · intro k j a b eq
    exact Nat.zero_ne_one (a.symm.trans (eq.trans b))

def table : Heap := fun _ => ⟨0, (ch 0).ty, 1⟩
def handle : Value := ⟨1, 1, 0⟩
def created := install initial (ch 0) handle
def shared := created.set (ch 1) (created.reg (ch 0))
def traffic : List Frame := [
  ⟨shared, syncOp 1 false, shared⟩, ⟨shared, syncOp 0 true, shared⟩,
  ⟨shared, .skip, shared⟩, ⟨created, .alias (ch 0) (ch 1), shared⟩, ⟨created, .skip, created⟩,
  ⟨initial, .fresh (ch 0), created⟩]

-- Two channel endpoints can really execute in this model, not just typecheck.
theorem trafficRuns : Execution noCalls table concurrent
    (.parallel .done .done) shared traffic := by
  have A : Alloc table initial (ch 0) handle :=
    ⟨rfl, by decide, rfl, by simp [fixedSize, ch], by decide⟩
  exact .snoc (.snoc (.snoc (.snoc (.snoc (.snoc .start (.seq .atom) (.fresh A))
    .thenB .skip) (.seq .atom) .alias) .thenB .skip) (.left .atom) .use)
      (.right .atom) .use

theorem trafficSafe : Six table traffic :=
  (soundness checkedBodies concurrentChecked trafficRuns).1

end Golemm.Examples

namespace Golemm.Examples

-- An arbitrary use can step even in the empty state. The theorem needs
-- typing: this actual trace has a nil target and violates the third claim.
theorem unsafeRuns : Execution noCalls table (.atom (.use accessX)) .done initial
    [⟨initial, .use accessX, initial⟩] := .snoc .start .atom .use

theorem unsafeFails : ¬ Six table [⟨initial, .use accessX, initial⟩] := by
  intro safe
  have bad : 0 < (initial.reg accessX.base).id :=
    safe.noNil ⟨initial, .use accessX, initial⟩ (by simp) _ .use
  exact Nat.lt_irrefl 0 bad

theorem unsafeRejected (r : Flow) :
    ¬ Typed noCalls whole empty (.atom (.use accessX)) r :=
  fun t => unsafeFails (soundness checkedBodies t unsafeRuns).1

-- Replacing a buffer while an alias exists cannot retire the old object.
theorem aliasPreventsFree {h : Heap} {s t : State} {o : Nat} {k : Reg}
    (root : (s.reg k).id = o) : ¬ Step h s (.collect o) t := by
  intro step
  cases step with
  | collect _ absent => exact absent k root

-- Ownership transfer: moving x consumes it; using x after move is rejected.
theorem noUseAfterMove : ¬ check (after (after (after empty (.fresh (ch 0))) (.fresh x)) (.move (ch 0) x)) (.borrow x) := by
  intro ok
  simp [check, after, Flow.put] at ok

-- Ownership transfer: aliasing x clears uniqueness; moving after alias is rejected.
def y : Reg := ⟨0, 3, ⟨.buffer, intTy⟩⟩
theorem noMoveAfterAlias :
    ¬ check (after (after (after empty (.fresh (ch 0))) (.fresh x)) (.alias x y)) (.move (ch 0) x) := by
  intro ok
  have hu := ok.2.2.2.1
  simp [after, Flow.put, Flow.unalias, x, y] at hu

end Golemm.Examples

namespace Golemm.Examples

-- for i := 0; i < len(x); i++ { x[i] = ...; x = make([]int, n) }
-- The old upper bound disappears, but the old proof of room for i++ remains.
def headFlow := after setup (.zero i)
def entered := after headFlow (.test i x)
def shorter := after entered (.fresh x)
def body : Code := .seq (.atom (.test i x))
  (.seq (.atom (.use accessX)) (.seq (.atom (.fresh x)) (.atom (.inc i))))
def counted : Code := .seq (.atom (.fresh x))
  (.seq (.atom (.fresh i)) (.seq (.atom (.zero i)) (.repeatBody body)))

theorem aliasesNotSiblings {L R : Region} {a b : Reg}
    (l : L a) (r : R b) (eq : a.thread = b.thread) : ¬ Apart L R :=
  fun sep => sep a b l r eq

theorem backEdge : (after shorter (.inc i)).Weakens headFlow := by
  simp [Flow.Weakens, shorter, entered, headFlow, setup, after, Flow.learn, Flow.put, empty, i, x]
  refine ⟨?_, ?_⟩
  · intro k eq ne _
    exact fun _ _ => eq ne ne
  · intro k eq ne
    exact ⟨eq, fun _ => ⟨eq, ne⟩⟩

theorem checkedLoop : Typed noCalls whole empty counted headFlow := by
  apply Typed.seq (Typed.atom (S := whole) (op := .fresh x) trivial trivial)
  apply Typed.seq (Typed.atom (S := whole) (op := .fresh i) trivial trivial)
  apply Typed.seq (Typed.atom (S := whole) (op := .zero i) (f := setup) trivial
    (by simp [check, setup, after, Flow.put, i]))
  apply Typed.loop
  refine .weaken (reflFlow _) ?_ backEdge
  exact .seq (.atom ⟨trivial, trivial⟩ (by simp [check, usable, sequence, headFlow, setup, after,
                                     Flow.put, i, x]))
    (.seq (.atom trivial (by simp [check, allowed, usable, sequence, accessX, selectField,
                                  headFlow, setup, after, Flow.learn, Flow.put, i, x]))
      (.seq (.atom trivial trivial) (.atom trivial
        (by simp [check, headFlow, setup, after, Flow.learn, Flow.put, i, x]))))

theorem loopSafe {h : Heap} {c : Code} {s : State} {l : List Frame}
    (r : Execution noCalls h counted c s l) : Six h l :=
  (soundness checkedBodies checkedLoop r).1

end Golemm.Examples
