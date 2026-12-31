import Golemm.Trace

namespace Golemm

-- No unordered ordinary conflict: two accesses with a conflict must be
-- sequenced on the same goroutine. Channel-only pairs are synchronizing.
def RaceFree (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ d ∈ log, ∀ a b, Hits e a → Hits d b → Conflict a b → a.actor = b.actor

def NoCorruption (h : Heap) (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ a, Hits e a → a.write = true →
    Permission (h a.obj) a.actor a.sync ∧ Legal h e.before e.op e.post

def NoNil (log : List Frame) : Prop :=
  ∀ e ∈ log, ∀ a, Hits e a → 0 < a.obj

def NoUAF (log : List Frame) : Prop :=
  log.Pairwise (fun next prev => ∀ a, Hits next a → ¬ Released prev a.obj)

def NoDoubleFree (log : List Frame) : Prop :=
  log.Pairwise (fun next prev => ∀ o, Released prev o → ¬ Released next o)

def AccessSafe (h : Heap) (log : List Frame) : Prop :=
  ∀ e ∈ log, Legal h e.before e.op e.post ∧
    ∀ a, Hits e a → e.post.life a.obj = .live

structure Six (h : Heap) (log : List Frame) : Prop where
  raceFree : RaceFree log
  noCorruption : NoCorruption h log
  noNil : NoNil log
  noUAF : NoUAF log
  noDoubleFree : NoDoubleFree log
  accessSafe : AccessSafe h log

variable {h : Heap} {s : State} {log : List Frame}

theorem consequences (P : PrefixOK h s log) : Six h log := by
  constructor
  · intro e he d hd a b ha hb conflict
    exact oneOwner ((P.certified e he).postLife a ha)
      ((P.certified d hd).postLife b hb) conflict
  · intro e he a ha _
    have C := P.certified e he
    exact ⟨(C.postLife a ha).permission,C.legal⟩
  · intro e he a ha
    exact ((P.certified e he).postLife a ha).positive
  · exact P.chronology.imp (fun later => later.noUseAfterFree)
  · exact P.chronology.imp (fun later => later.noDoubleFree)
  · intro e he
    have C := P.certified e he
    exact ⟨C.legal, fun a ha => (C.postLife a ha).live⟩

theorem SG {N : Type} {p : Program N} {f : N → Flow} {n : N}
    (A : Accepted p f) (R : Run p h n s log) :
    Six h log ∧ ∀ k, (f n).active k → 0 < (s.reg k).id ∧ s.life (s.reg k).id = .live := by
  obtain ⟨I,P⟩ := inductionSG A R
  exact ⟨consequences P, fun k a => ⟨(I.root k a).positive,(I.root k a).live⟩⟩

end Golemm
