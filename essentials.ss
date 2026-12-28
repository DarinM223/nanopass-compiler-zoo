(import (nanopass))

(define-language R1
  (terminals
   (int (i))
   (var (v)))
  (Exp (e body)
       v
       i
       (read)
       (- e)
       (+ e0 e1)
       (let ([v e]) body)))
(define-parser parse-R1 R1)

(define-language C0
  (terminals
   (int (i))
   (var (v))
   (label (l)))
  (entry Program)
  (Arg (a) i v)
  (Exp (e) a (read) (- a) (+ a0 a1))
  (Stmt (s) (assign v e))
  (Tail (t) (return e) (seq s t))
  (Program (p) (program ([l* t*] ...))))
(define-parser parse-C0 C0)

(define-pass interp-R1 : R1 (e) -> * (int)
  (Exp : Exp (e [env '()]) -> * (int)
       [,i i]
       [(read)
        (define r (read))
        (cond [(int? r) r]
              [else (error 'interp-R1 "expected an integer" r)])]
       [(- ,[e]) (- e)]
       [(+ ,[e1] ,[e2]) (+ e1 e2)]
       [,v (cond [(assq v env) => cdr]
                 [else (error 'interp-R1 "symbol not found")])]
       [(let ([,v ,[e]]) ,body)
        (let ([env (cons (cons v e) env)])
          (Exp body env))])
  (Exp e '()))

(define (mk-fresh)
  (let ([counter 0])
    (lambda (sym)
      (let ([result
             (string->symbol (string-append (symbol->string sym)
                                            (number->string counter)))])
        (set! counter (fx1+ counter))
        result))))

(define-pass uniquify : R1 (e) -> R1 ()
  (definitions (define fresh (mk-fresh)))
  (Exp : Exp (e [env '()]) -> Exp ()
       [,v (cond [(assq v env) => cdr]
                 [else v])]
       [(let ([,v ,[e]]) ,body)
        (let ([v2 (fresh v)])
          `(let ([,v2 ,e]) ,(Exp body (cons (cons v v2) env))))]))

(define-pass remove-complex : R1 (e) -> R1 ()
  (definitions
    (define fresh (mk-fresh))
    (define (tmp) (fresh '*tmp*))
    (define (make-lets bindings body)
      (with-output-language (R1 Exp)
        (fold-right (lambda (b acc)
                      `(let ([,(car b) ,(cdr b)]) ,acc))
                    body bindings))))
  (Exp : Exp (e) -> Exp ()
       [(+ ,e0 ,e1)
        (let-values ([(a0 b0) (Atom e0)]
                     [(a1 b1) (Atom e1)])
          (make-lets (append b0 b1) `(+ ,a0 ,a1)))]
       [(- ,e)
        (let-values ([(a b) (Atom e)])
          (make-lets b `(- ,a)))])
  (Atom : Exp (e) -> * (atom bindings)
        [,i (values i '())]
        [,v (values v '())]
        [else (let ([t (tmp)]) (values t (list (cons t (Exp e)))))]))

(define-pass explicate-control : R1 (e) -> C0 ()
  ;; TODO: implement this
  )

(define (int? x)
  (and (and (integer? x) (exact? x))
       (<= (- (expt 2 60)) x (- (expt 2 60) 1))))
(define var? symbol?)

(define (test-interp-R1 e) (interp-R1 (parse-R1 e)))
(define (test-uniquify e) (unparse-R1 (uniquify (parse-R1 e))))
(define (test-remove-complex e) (unparse-R1 (remove-complex (parse-R1 e))))

(test-interp-R1 '(let ([x 1]) (+ x 1)))
(test-uniquify '(let ([x 1]) (let ([x 2]) (+ x 1))))
(test-remove-complex '(+ (+ 1 2) (+ 3 4)))
;; not flattening lets is ok here, not strictly ANF form
(test-remove-complex '(+ 1 (let ([x 2]) (+ x 3))))
