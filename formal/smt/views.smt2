; Inductive verification conditions, with free constants universally
; quantified by refuting the disjunction of all counterexamples.
(set-logic QF_LIA)
(define-fun maxInt () Int 9223372036854775807)
; t = storage type, u = element type exposed by the descriptor
; n = length, c = capacity, b = initialized extent, all in elements.
(define-fun View ((t Int) (u Int) (n Int) (c Int) (b Int)) Bool
  (and (= t u) (<= 0 n) (<= n c) (<= c b) (<= b maxInt)))
(define-fun Head ((i Int)) Bool (and (<= 0 i) (<= i maxInt)))
(define-fun At ((f Bool) (i Int) (n Int)) Bool
  (=> f (and (<= 0 i) (< i n))))
(define-fun Access ((t Int) (u Int) (i Int) (limit Int) (b Int)) Bool
  (and (= t u) (<= 0 i) (< i limit) (< i b)))

(declare-const t Int)
(declare-const u Int)
(declare-const n Int)
(declare-const c Int)
(declare-const b Int)
(declare-const d Int)
(declare-const i Int)
(declare-const j Int)
(declare-const m Int)
(declare-const f Bool)
(define-fun v () Bool (View t u n c b))
(define-fun atEntry () Bool (At f i n))

; Initialized array, string bytes, or slice. Indirection into a cell.
(define-fun init () Bool
  (and (=> (and (<= 0 n) (<= n maxInt)) (View t t n n n))
       (Access t t 0 1 1) (Head 0) (At false i n)))
; S15. No bounds test at the use site of a previously established fact.
(define-fun indexOK () Bool
  (and (=> (and v atEntry f) (Access t u i n b))
       (=> (and v (<= 0 i) (< i n)) (Access t u i n b))))
; S16, S18. A new i or length is arbitrary. This also covers clearing
; facts at a join. Ordinary writes leave i and n unchanged.
(define-fun transfer () Bool
  (and (=> (and (<= 0 i) (< i n)) (At true i n))
       (=> atEntry (At false j n))
       (=> atEntry (At false i m))
       (=> (and atEntry (= i j) (= n m)) (At f j m))))
; S17. Re-evaluate the length on each iteration. Even if the body
; replaces the slice, the counter used by the post is unchanged.
(define-fun counted () Bool
  (=> (and v (Head i) (< i n))
      (and (At true i n) (Head (+ i 1)))))
; Append may use capacity, indexing may only use length.
(define-fun reuse () Bool
  (=> (and v (< n c))
      (and (Access t u n c b) (View t u (+ n 1) c b))))
; d supplied by successful allocation. j is arbitrary in the old prefix.
(define-fun grow () Bool
  (=> (and v (= n c) (< n d) (<= d maxInt))
      (and (View u u (+ n 1) d d) (Access u u n d d)
           (=> (and (<= 0 j) (< j n))
               (and (Access t u j n b) (Access u u j d d))))))
(assert (not (and init indexOK transfer counted reuse grow)))
(check-sat)
