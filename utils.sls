(library (utils)
  (export set-cons intersect union difference
          define-pass/exhaustive
          trace-define-pass/exhaustive
          echo-define-pass/exhaustive)
  (import (chezscheme) (nanopass))

  (define set-cons
    (lambda (x set)
      (if (memq x set)
          set
          (cons x set))))

  ;;; construct the intersection of 0 to n sets
  (define intersect
    (lambda set*
      (if (null? set*)
          '()
          (fold-left (lambda (seta setb)
                       (let loop ([seta seta] [fset '()])
                         (if (null? seta)
                             fset
                             (let ([a (car seta)])
                               (if (memq a setb)
                                   (loop (cdr seta) (cons a fset))
                                   (loop (cdr seta) fset))))))
                     (car set*) (cdr set*)))))

  ;;; construct the union of 0 to n sets
  (define union
    (lambda set*
      (if (null? set*)
          '()
          (fold-left (lambda (seta setb)
                       (let loop ([setb setb] [seta seta])
                         (if (null? setb)
                             seta
                             (loop (cdr setb) (set-cons (car setb) seta)))))
                     (car set*) (cdr set*)))))

  ;;; construct the difference of 0 to n sets
  (define difference
    (lambda set*
      (if (null? set*)
          '()
          (fold-right (lambda (setb seta)
                        (let loop ([seta seta] [final '()])
                          (if (null? seta)
                              final
                              (let ([a (car seta)])
                                (if (memq a setb)
                                    (loop (cdr seta) final)
                                    (loop (cdr seta) (cons a final)))))))
                      (car set*) (cdr set*)))))

  (meta define (check-exhaustive id)
    (lambda (stx)
      (syntax-case stx ()
        [(_ rest ...)
         (with-syntax ([id id])
           (let ([form #'(id rest ...)])
             (let loop ([x (expand (syntax->datum form))])
               (cond
                [(equal? x "no matching clause for input ~s in processor ~s")
                 (syntax-error
                  stx "pass appears nonexhaustive (fallback error detected)")]
                [(pair? x) (loop (car x)) (loop (cdr x))]))
             form))])))

  (define-syntax define-pass/exhaustive
    (check-exhaustive #'define-pass))
  (define-syntax trace-define-pass/exhaustive
    (check-exhaustive #'trace-define-pass))
  (define-syntax echo-define-pass/exhaustive
    (check-exhaustive #'echo-define-pass)))

;; Local Variables:
;; eval: (put 'meta 'scheme-indent-function 2)
;; eval: (put 'with-output-language 'scheme-indent-function 1)
;; eval: (put 'nanopass-case 'scheme-indent-function 2)
;; End:
