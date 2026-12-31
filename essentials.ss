(import (nanopass)
        (utils))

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
  (Program (p) (program ([l* . t*] ...))))
(define-parser parse-C0 C0)

(define-language C0-locals
  (extends C0)
  (Locals (locs) (+ (locals . (v* ...))))
  (Program (p)
           (- (program ([l* . t*] ...)))
           (+ (program (locs) ([l* . t*] ...)))))
(define-parser parse-C0-locals C0-locals)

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
  (Arg : Exp (e) -> Arg ())
  (Exp : Exp (e) -> Exp ())
  (Tail : Exp (e) -> Tail ()
        [(let ([,v ,e]) ,[t]) (Assign e v t)]
        [else `(return ,(Exp e))])
  (Assign : Exp (e v tail) -> Tail ()
          [(let ([,v2 ,e2]) ,e3) (Assign e2 v2 (Assign e3 v tail))]
          [else `(seq (assign ,v ,(Exp e)) ,tail)])
  (Program : Exp (e) -> Program ()
           [else (let ([tail (Tail e)]) `(program ((,'start . ,tail))))]))

(define-pass uncover-locals : C0 (p) -> C0-locals ()
  (definitions (define locals '()))
  (Exp : Exp (e) -> Exp () [,v (set! locals (set-cons v locals)) v])
  (Stmt : Stmt (s) -> Stmt ()
        [(assign ,v ,[e]) (set! locals (set-cons v locals)) `(assign ,v ,e)])
  (Program : Program (p) -> Program ()
           [(program ([,l* . ,[t*]] ...))
            `(program ((locals . (,locals ...))) ([,l* . ,t*] ...))]))

(define (int? x)
  (and (and (integer? x) (exact? x))
       (<= (- (expt 2 60)) x (- (expt 2 60) 1))))
(define var? symbol?)
(define label? symbol?)

(define (test-interp-R1 e) (interp-R1 (parse-R1 e)))
(define (test-uniquify e) (unparse-R1 (uniquify (parse-R1 e))))
(define (test-remove-complex e) (unparse-R1 (remove-complex (parse-R1 e))))
(define (test-explicate-control e)
  (unparse-C0 (explicate-control (parse-R1 e))))
(define (test-uncover-locals e)
  (unparse-C0-locals (uncover-locals (parse-C0 e))))

(test-interp-R1 '(let ([x 1]) (+ x 1)))
(test-uniquify '(let ([x 1]) (let ([x 2]) (+ x 1))))
(test-remove-complex '(+ (+ 1 2) (+ 3 4)))
;; not flattening lets is ok here, not strictly ANF form
(test-remove-complex '(+ 1 (let ([x 2]) (+ x 3))))
(test-explicate-control (test-remove-complex '(+ 1 (let ([x 2]) (+ x 3)))))
(test-uncover-locals
 (test-explicate-control (test-remove-complex '(+ 1 (let ([x 2]) (+ x 3))))))

;; Local Variables:
;; eval: (put 'Assign 'scheme-indent-function 2)
;; eval: (put 'meta 'scheme-indent-function 2)
;; eval: (put 'with-output-language 'scheme-indent-function 1)
;; eval: (put 'nanopass-case 'scheme-indent-function 2)
;; End:
