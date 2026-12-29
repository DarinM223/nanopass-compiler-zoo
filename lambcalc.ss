(import (nanopass)
        (utils)
        (delimcc))

(define-language Lam0
  (terminals (int (i)) (var (v)))
  (Exp (e)
       i
       v
       (lambda v e)
       (e e* ...)
       (if e0 e1 e2)
       (+ e e* ...)
       (- e e* ...)
       (* e e* ...)))
(define-parser parse-Lam0 Lam0)

(define-language Lam1
  (extends Lam0)
  (Exp (e)
       (- (e e* ...)
          (+ e e* ...)
          (- e e* ...)
          (* e e* ...))
       (+ (e e*)
          (+ e e*)
          (- e e*)
          (* e e*))))
(define-parser parse-Lam1 Lam1)

(define-language Anf0
  (terminals (int (i)) (var (v)))
  (entry Exp)
  (Value (val) i v (global v))
  (Exp (e body)
       val
       (let/fun (v v* ...) body e)
       (let/join (v (maybe v?)) body e)
       (jump v val?)
       (if val e0 e1)
       (let v (v* val ...) e)
       (let+ v val0 val1 e)
       (let- v val0 val1 e)
       (let* v val0 val1 e)))
(define-parser parse-Anf0 Anf0)

(define-language Anf1
  (extends Anf0)
  (Exp (e body)
       (+ (let/tuple v (val ...) e)
          (let/proj v0 v1 i e))))
(define-parser parse-Anf1 Anf1)

(define-language Anf2
  (extends Anf1)
  (entry Program)
  (Exp (e body) (- (let/fun (v v* ...) body e)
                   (let/join (v (maybe v?)) body e)))
  (Join (j) (+ (join (v (maybe v?)) body)))
  (Func (f) (+ (fun (v v* ...) j* ...)))
  (Program (p) (+ (program f* ...))))
(define-parser parse-Anf2 Anf2)

(define (int? x)
  (and (and (integer? x) (exact? x))
       (<= (- (expt 2 60)) x (- (expt 2 60) 1))))
(define var? symbol?)

(define-pass simplify-Lam0 : Lam0 (e) -> Lam1 ()
  (Exp : Exp (e) -> Exp ()
       [(,[e] ,[e*] ...) (fold-left (lambda (acc e) `(,acc ,e)) e e*)]
       [(+ ,[e] ,[e*] ...) (fold-left (lambda (acc e) `(+ ,acc ,e)) e e*)]
       [(- ,[e] ,[e*] ...)
        (if (null? e*)
            `(- 0 ,e)
            (fold-left (lambda (acc e) `(- ,acc ,e)) e e*))]
       [(* ,[e] ,[e*] ...) (fold-left (lambda (acc e) `(* ,acc ,e)) e e*)]))

(define fresh
  (let ([counter 0])
    (lambda (sym)
      (let ([result (string->symbol (string-append (symbol->string sym)
                                                   (number->string counter)))])
        (set! counter (fx1+ counter))
        result))))

(define-pass alpha-rename-Lam1 : Lam1 (e) -> Lam1 ()
  (Exp : Exp (e [env '()]) -> Exp ()
       [,v (cond [(assq v env) => cdr]
                 [else (error 'alpha-rename-Lam1 "Invalid variable")])]
       [(lambda ,v ,e)
        (let* ([v1 (fresh v)]
               [e1 (Exp e (cons (cons v v1) env))])
          `(lambda ,v1 ,e1))]))

(define-pass anf-convert-Lam1 : Lam1 (e) -> Anf0 ()
  (definitions
    (define-syntax (emit stx)
      (syntax-case stx ()
        [(_ k form) #'(with-output-language (Anf0 Exp) (shift k `form))])))
  (Exp : Exp (e) -> Exp () [else (reset (Value e))])
  (Value : Exp (e) -> Value ()
         [(lambda ,v ,[body])
          (let ([f (fresh 'f)]) (emit k (let/fun (,f ,v) ,body ,(k f))))]
         [(if ,[val] ,e1 ,e2)
          (let* ([j (fresh 'j)]
                 [p (fresh 'p)]
                 [t (with-output-language (Anf0 Exp)
                      (reset `(jump ,j ,(Value e1))))]
                 [f (with-output-language (Anf0 Exp)
                      (reset `(jump ,j ,(Value e2))))])
            (emit k (let/join (,j ,p) ,(k p) (if ,val ,t ,f))))]
         [(,[val0] ,[val1])
          (let ([r (fresh 'r)]) (emit k (let ,r (,val0 ,val1) ,(k r))))]
         [(+ ,[val0] ,[val1])
          (let ([r (fresh 'r)]) (emit k (let+ ,r ,val0 ,val1 ,(k r))))]
         [(- ,[val0] ,[val1])
          (let ([r (fresh 'r)]) (emit k (let- ,r ,val0 ,val1 ,(k r))))]
         [(* ,[val0] ,[val1])
          (let ([r (fresh 'r)]) (emit k (let* ,r ,val0 ,val1 ,(k r))))]))

(define-pass closure-convert-Anf0 : Anf0 (e) -> Anf1 ()
  (definitions (define (free v env) (if (memq v env) (list v) '())))
  (Free : Exp (e [env '()]) -> * (free-vars)
        [,i '()]
        [,v (free v env)]
        [(global ,v) (free v env)]
        [(let/fun (,v ,v* ...)
                  ,[body (union v* env) -> * fbody]
                  ,[e (set-cons v env) -> * fe])
         (union fbody fe)]
        [(let/join (,v ,v?)
                   ,[body (if v? env (set-cons v? env)) -> * fbody]
                   ,[e -> * fe])
         (union fbody fe)]
        [(jump ,v ,val?) (if val? (free v env) '())]
        [(if ,val ,[* fe0] ,[* fe1]) (union (free val env) fe0 fe1)]
        [(let ,v (,v* ,val ...) ,[e (set-cons v env) -> * fe])
         (union fe
                (free v* env)
                (apply union (map (lambda (x) (free x env)) val)))]
        [(let+ ,v ,val0 ,val1 ,[e (set-cons v env) -> * fe])
         (union (free val0 env) (free val1 env) fe)]
        [(let- ,v ,val0 ,val1 ,[e (set-cons v env) -> * fe])
         (union (free val0 env) (free val1 env) fe)]
        [(let* ,v ,val0 ,val1 ,[e (set-cons v env) -> * fe])
         (union (free val0 env) (free val1 env) fe)])
  (Exp : Exp (e) -> Exp ()
       [(let/fun (,v ,v* ...) ,body ,e)
        (let* ([env (fresh 'env)]
               [fvs (difference (Free body '()) v*)]
               [converted-body (Exp body)]
               [proj-body
                (let loop ([i 1] [fvs fvs])
                  (if (null? fvs)
                      converted-body
                      `(let/proj ,(car fvs) ,env ,i
                                 ,(loop (fx1+ i) (cdr fvs)))))])
          `(let/fun (,v ,env ,v* ...) ,proj-body
                    (let/tuple ,v ((global ,v) ,fvs ...) ,(Exp e))))]
       [(let ,v (,v* ,val ...) ,[e])
        (let ([ptr (fresh v*)])
          `(let/proj ,ptr ,v* 0 (let ,v (,ptr ,v* ,val ...) ,e)))]))

(define-pass hoist-Anf1 : Anf1 (e) -> Anf2 ()
  (definitions
    (define fs '())
    (define js (make-parameter '())))
  (Exp : Exp (e) -> Exp ()
       [(let/fun (,v ,v* ...) ,body ,[e])
        (parameterize ([js '()])
          (let* ([body (Exp body)]
                 [entry (fresh 'entry)]
                 [fn (with-output-language (Anf2 Func)
                       `(fun (,v ,v* ...) ,(js) ...
                             (join (,entry ,#f) ,body)))])
            (set! fs (cons fn fs))))
        e]
       [(let/join (,v ,v?) ,[body] ,[e])
        (let ([join (with-output-language (Anf2 Join)
                      `(join (,v ,v?) ,body))])
          (js (cons join (js)))
          e)])
  (let ([body (Exp e)]
        [entry (fresh 'entry)])
    `(program ,fs ... (fun (main) ,(js) ... (join (,entry #f) ,body)))))

(define (test-simplify-Lam0 e)
  (unparse-Lam1 (simplify-Lam0 (parse-Lam0 e))))
(define (test-alpha-rename-Lam1 e)
  (unparse-Lam1 (alpha-rename-Lam1 (parse-Lam1 e))))
(define (test-anf-convert-Lam1 e)
  (unparse-Anf0 (anf-convert-Lam1 (parse-Lam1 e))))
(define (test-closure-convert-Anf0 e)
  (unparse-Anf1 (closure-convert-Anf0 (parse-Anf0 e))))
(define (test-hoist-Anf1 e)
  (unparse-Anf2 (hoist-Anf1 (parse-Anf1 e))))

(test-simplify-Lam0 '(+ 1 2 3 4))
(test-simplify-Lam0 '(- 1 2 3 4))
(test-simplify-Lam0 '(- 1))
(test-alpha-rename-Lam1 '(lambda x (lambda x (+ x 1))))
(test-anf-convert-Lam1 '((lambda x (+ x 1)) 1))
(test-anf-convert-Lam1
 '((lambda x (if (+ x 1) ((lambda y (+ x y)) 1) (* x 3))) 1))
(test-closure-convert-Anf0
 (test-anf-convert-Lam1 '(((lambda x (lambda y (+ x y))) 1) 2)))
(test-hoist-Anf1
 (test-closure-convert-Anf0
  (test-anf-convert-Lam1 '(((lambda x (lambda y (+ x y))) 1) 2))))

;; Local Variables:
;; eval: (put 'meta 'scheme-indent-function 2)
;; eval: (put 'with-output-language 'scheme-indent-function 1)
;; eval: (put 'nanopass-case 'scheme-indent-function 2)
;; End:
