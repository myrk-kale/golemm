import Golemm.Data
import Golemm.Control

namespace Golemm

-- Bind the field update to the allocation's actual element type. A base
-- with the wrong type or an invalid path cannot use this lemma.
theorem fieldStore {D : Functions} {S : Region} {main a : Code} {r : Flow}
    {h : Heap} {s : State} {log : List Frame} {before post : State}
    {req : Use} {old new value : Raw}
    (B : Bodies D) (T : Typed D S empty main r) (E : Execution D h main a s log)
    (seen : (⟨before,.use req,post⟩ : Frame) ∈ log)
    (init : Fits old (h (before.reg req.base).id).ty.elem)
    (rhs : Fits value req.target) (update : Replace value old req.path new) :
    Fits new (h (before.reg req.base).id).ty.elem ∧ ∀ o, ¬ Contains o new := by
  have safe := (soundness B T E).1
  have accessOK : AccessOK h before req := safe.accessSafe _ seen req rfl
  have sel : ∀ {d p t}, Field d p t → selectField d p = some t := by
    intro d p t deriv
    induction deriv with
    | root => rfl
    | left _ ih | right _ ih => simpa [selectField] using ih
  have stored := writePreserves init rhs (sel accessOK.field) update
  exact ⟨stored,transport stored⟩

end Golemm
