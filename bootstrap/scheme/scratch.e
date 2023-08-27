;;;;; This is -*- epsilon -*- with some Scheme
;;;;; Tentative code

;;;;; Copyright (C) 2016 Luca Saiu

;;;;; This file is part of GNU epsilon.

;;;;; GNU epsilon is free software: you can redistribute it and/or modify
;;;;; it under the terms of the GNU General Public License as published by
;;;;; the Free Software Foundation, either version 3 of the License, or
;;;;; (at your option) any later version.

;;;;; GNU epsilon is distributed in the hope that it will be useful,
;;;;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;;;;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;;;;; GNU General Public License for more details.

;;;;; You should have received a copy of the GNU General Public License
;;;;; along with GNU epsilon.  If not, see <http://www.gnu.org/licenses/>.



;;;;; Scratch for compilation
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

#;(e1:define-macro (e1:assert condition . stuff)
  `(e1:unless ,condition
     (e1:call e1:error "assertion violated")))
#;(e1:define-macro (e1:require condition . stuff)
  `(e1:unless ,condition
     (e1:call e1:error "requirement violated")))
#;(e1:define-macro (e1:error first-argument . stuff)
  `(e1:call e1:error ,first-argument))

#;(e1:define (printer:write-sexpression port se)
  (fio:write-to port "#<sexpression>"))


;;;;; Scratch
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(e1:define m (map:empty-list-eq? (e1:value fixnum:<) (e1:value fixnum:=)))
(e1:define mA (map:with m 1 2))
(e1:define mB (map:with (map:with m 1 2) 2 3))
(e1:define mC (map:with-lists m
                              (list:list 1 1 2 3 4 5 6 7 8)
                              (list:list 9 10 20 30 40 50 60 70 80)))

;;;;; Constraint hypergraph
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;; A constraint hypergraph ????
(e1:define-record csp:hypergraph
  ;; A map from each variable to its domain, as a set of values.
  variable-to-value-set

  ;; A multimap mapping every existing domain size (a natural number) into a
  ;; variable set.  This makes it fast to check whether some variable has an
  ;; empty domain, and to run the Minimum-Remaining-Values heuristic.
  domain-size-to-variable-set

  ;; A simple map mapping an arbitrary unique id into a weighed constraint.
  ;; This indirection is useful when a constraint is instantiated: instead of
  ;; consistently replacing the datum associated to several variables we can
  ;; simply replace one binding here.
  id-to-weighed-constraint

  ;; A map mapping every variable into the set of weighed constraint ids
  ;; involving it.  This is useful for making instantiation fast after a
  ;; variable has been choosen, and also to implement the Degree heuristic.
  variable-to-id-set
  ;; FIXME: add map convenience procedures for the set data representation.
  )

;;; Nullary constraints are not held in the hypergraph: they are evaluated when
;;; a hypergraph is built, but they are no longer useful after that point.


;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(e1:define (pl xs)
  (e1:dolist (x xs)
    (fio:write (i x) " "))
  (fio:write "\n"))

(e1:define (t size)
  (e1:dolist-combinations-up-to (xs (list:list 0 1 2) size)
    (pl xs)))

(e1:define xss
  (list:list (list:list 1 2 3 4)
             (list:list 10 20)
             (list:list 100 200 300)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;;;;; Generalizing this will be a nice testcase for functplates
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(e1:define 4:*-table
  (buffer:make (fixnum:** 2 8)))
(e1:define (4:*-table-initialize!)
  (e1:dotimes (i (fixnum:** 2 4))
    (e1:dotimes (j (fixnum:** 2 4))
      (buffer:set! 4:*-table
                   (fixnum:bitwise-or (fixnum:left-shift i 4)
                                      j)
                   (fixnum:* i j)))))
(4:*-table-initialize!)

(e1:define (4:* a b)
  (buffer:get 4:*-table (fixnum:bitwise-or (fixnum:left-shift a 4)
                                           b)))

(e1:define (4:low a)
  (fixnum:bitwise-and a
                      (fixnum:1- (fixnum:** 2 4))))
(e1:define (4:high a)
  (fixnum:arithmetic-right-shift a 4))

(e1:define (8-4:* a b)
  (fixnum:+ (fixnum:left-shift (4:* (4:high a)
                                    b)
                               4)
            (4:* (4:low a)
                 b)))

(e1:define (8:* a b)
  (fixnum:+ (8-4:* a (4:low b))
            (fixnum:left-shift (8-4:* a (4:high b))
                               4)))

(e1:define (t)
  (e1:dotimes (i (fixnum:** 2 8))
    (e1:dotimes (j (fixnum:** 2 4))
      (e1:let ((p (fixnum:* i j))
               (8p (8:* i j)))
        #;(fio:write (i i) ", " (i j) "\n")
        (e1:unless (fixnum:= p 8p)
          (fio:write (i i) "  * " (i j) " = " (i p) "\n")
          (fio:write (i i) " 8* " (i j) " = " (i 8p) "\n"))))))


;;;;; Scratch for set!
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

#;(e1:load "../../bootstrap/scheme/scratch.e-set")

(e1:define d (dlist:empty))
(dlist:append-elements! d 1)
(dlist:append-elements! d 2)
(dlist:prepend-elements! d 0)
(dlist:prepend-elements! d -1)
(dlist:append-elements! d 3)

(e1:define (plot-loop file f from to step)
  (e1:when (fixedpoint:<= from to)
    (fio:write-to file (f from) "\t" (f (e1:call-closure f from)) "\n")
    (plot-loop file f (fixedpoint:+ from step) to step)))
(e1:define (plot f from to)
  (e1:let ((file (io:open-file "/tmp/myf.data" io:write-mode)))
    (fio:write-to file "# x\tf(x)\n")
    (plot-loop file f from to (fixnum:/ (fixedpoint:- to from) 300))
    (io:close-file file))
  (fio:write "set grid; plot [0:3.2][-1:1] \"/tmp/myf.data\" title \"f\", atan(x) title \"atan\" \n"))
