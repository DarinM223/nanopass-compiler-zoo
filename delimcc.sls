(library (delimcc)
  (export shift shift0 reset abort)
  (import (except (scheme) reset abort))
  (import (only $system $null-continuation))

  (module (virtual-register)
    (export define-virtual-register)
    (import (chezscheme))
    (meta define virtual-reg-counter 0)
    (define-syntax (define-virtual-register stx)
      (syntax-case stx ()
        [(_ id)
         (let ([r virtual-reg-counter])
           (set! virtual-reg-counter (add1 virtual-reg-counter))
           #`(define-syntax id
               (identifier-syntax
                [id (virtual-register #,r)]
                [(set! id e) (set-virtual-register! #,r e)])))])))

  (define-virtual-register prompt-stack)

  (define (prompt-stack-pop!)
    (if (null? prompt-stack)
        (error 'prompt-stack-pop! "no prompt set")
        (let ([k (car prompt-stack)])
          (set! prompt-stack (cdr prompt-stack))
          k)))

  (define (reset* th)
    (call/cc
     (lambda (k)
       (set! prompt-stack (cons k prompt-stack))
       (call-in-continuation
        $null-continuation
        (lambda ()
          (let* ([r (th)]
                 [h (prompt-stack-pop!)])
            (call-in-continuation h (lambda () r))))))))

  (define-syntax reset
    (syntax-rules ()
      [(_ body ...) (reset* (lambda () body ...))]))

  (define (shift* f)
    (call/cc
     (lambda (k)
       (call-in-continuation
        $null-continuation
        (lambda ()
          (let* ([r (f (lambda (x)
                         (call/cc
                          (lambda (k1)
                            (set! prompt-stack (cons k1 prompt-stack))
                            (call-in-continuation k (lambda () x))))))]
                 [h (prompt-stack-pop!)])
            (call-in-continuation h (lambda () r))))))))

  (define-syntax shift
    (syntax-rules ()
      [(_ k body ...) (shift* (lambda (k) body ...))]))

  (define-syntax abort*
    (syntax-rules ()
      [(_ e)
       (let ([h (prompt-stack-pop!)])
         (call-in-continuation h (lambda () e)))]))

  (define (abort x) (abort* x))

  (define (shift0* f)
    (call/cc
     (lambda (k)
       (abort*
        (f (lambda (x)
             (call/cc
              (lambda (k1)
                (set! prompt-stack (cons k1 prompt-stack))
                (call-in-continuation k (lambda () x))))))))))

  (define-syntax shift0
    (syntax-rules ()
      [(_ k body ...) (shift0* (lambda (k) body ...))]))

  (set! prompt-stack '()))
