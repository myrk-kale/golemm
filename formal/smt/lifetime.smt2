; One allocation identity x. Group A contains one arbitrary goroutine,
; group B all the others. Keep access history even after the last root drops.
; Obj(x, stage, channel, rootA, rootB, readA, writeA, readB, writeB)
; stage 0 unused, 1 live, 2 retired, 3 would be a second retirement.
(set-logic HORN)
(declare-rel Obj (Int Int Bool Bool Bool Bool Bool Bool Bool))
(declare-rel Retire (Int Int Bool Bool Bool Bool Bool Bool Bool))
(declare-rel Bad ())
(declare-var x Int)
(declare-var t Int)
(declare-var ch Bool)
(declare-var a Bool)
(declare-var b Bool)
(declare-var ra Bool)
(declare-var wa Bool)
(declare-var rb Bool)
(declare-var wb Bool)

(rule (=> (>= x 0) (Obj x 0 false false false false false false false)))
; Fresh identity, arbitrary kind, allocated on either side.
(rule (=> (and (Obj x 0 false false false false false false false) (> x 0))
          (Obj x 1 ch true false false false false false)))
(rule (=> (and (Obj x 0 false false false false false false false) (> x 0))
          (Obj x 1 ch false true false false false false)))

; S06/S14. Only a channel handle can cross the cut. Copies staying on
; the same side and data messages do not change the projection.
(rule (=> (and (Obj x t ch a b ra wa rb wb) ch (or a b))
          (Obj x t ch true true ra wa rb wb)))
; The last root on one side disappears. A root includes temporary,
; suspended and pending uses. Collection can be delayed indefinitely.
(rule (=> (Obj x t ch a b ra wa rb wb)
          (Obj x t ch false b ra wa rb wb)))
(rule (=> (Obj x t ch a b ra wa rb wb)
          (Obj x t ch a false ra wa rb wb)))
(rule (=> (and (Obj x t ch a b ra wa rb wb) (= t 1) (not a) (not b))
          (Retire x t ch a b ra wa rb wb)))
(rule (=> (Retire x t ch a b ra wa rb wb)
          (Obj x (+ t 1) ch a b ra wa rb wb)))
(rule (=> (and (Retire x t ch a b ra wa rb wb) (or a b (not (= t 1)))) Bad))

; Ordinary accesses need a local root. No liveness or exclusivity test.
; For channels, send/receive are synchronizing and preserve all flags.
(rule (=> (and (Obj x t ch a b ra wa rb wb) a (not ch))
          (Obj x t ch a b true wa rb wb)))
(rule (=> (and (Obj x t ch a b ra wa rb wb) a (not ch))
          (Obj x t ch a b ra true rb wb)))
(rule (=> (and (Obj x t ch a b ra wa rb wb) b (not ch))
          (Obj x t ch a b ra wa true wb)))
(rule (=> (and (Obj x t ch a b ra wa rb wb) b (not ch))
          (Obj x t ch a b ra wa rb true)))

; Counterexamples: null, dangling root, second retirement, conflicting
; ordinary accesses (including accesses at different times), or escape.
(rule (=> (and (Obj x t ch a b ra wa rb wb) (or a b) (= x 0)) Bad))
(rule (=> (and (Obj x t ch a b ra wa rb wb) (or a b) (not (= t 1))) Bad))
(rule (=> (and (Obj x t ch a b ra wa rb wb) (> t 2)) Bad))
(rule (=> (and (Obj x t ch a b ra wa rb wb)
               (or (and wa (or rb wb)) (and wb ra))) Bad))
(rule (=> (and (Obj x t ch a b ra wa rb wb) (not ch) a b) Bad))
(query Bad)
