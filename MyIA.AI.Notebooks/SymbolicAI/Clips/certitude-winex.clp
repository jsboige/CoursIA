;;; certitude-winex.clp -- mecanisme des facteurs de certitude de WINEX, extrait verbatim.
;;;
;;; Source : exemples officiels de CLIPS 6.4.2, fichier wine.clp
;;;   (WINEX, "The WINe EXpert system", CLIPS Version 6.4 Example).
;;;   Archive : clips_examples_642.tar.gz, https://sourceforge.net/projects/clipsrules/files/CLIPS/6.4.2/
;;;   sha256 de l'archive : 0d19ee82765de7fff605029ec51ac0c4423555a181f46404f926db8e467a97a4
;;;   sha256 de wine.clp  : cf7d3ace2932c8a69982003aba942f07e2109f5c713967206280c88d84ddf62c
;;; Statut : CLIPS est dans le domaine public depuis 1996 (https://www.clipsrules.net/).
;;;
;;; Repris sans modification : lignes 14, 34-37, 45-53 et 135-186 de wine.clp.
;;; Laisses de cote : les questions posees a l'utilisateur (ask-question), la regle MAIN::start
;;; (qui pose (set-fact-duplication TRUE) puis enchaine les modules du vin) et toute
;;; la base de connaissances sur le vin. Le carnet CLIPS-02 pose lui-meme
;;; (set-fact-duplication TRUE) et fournit sa propre base de regles.

;;; --- wine.clp, ligne 14 ---
(defmodule MAIN (export ?ALL))

;;; --- wine.clp, lignes 34-37 ---
(deftemplate MAIN::attribute
   (slot name)
   (slot value)
   (slot certainty (default 100.0)))

;;; --- wine.clp, lignes 45-53 ---
(defrule MAIN::combine-certainties ""
  (declare (salience 100)
           (auto-focus TRUE))
  ?rem1 <- (attribute (name ?rel) (value ?val) (certainty ?per1))
  ?rem2 <- (attribute (name ?rel) (value ?val) (certainty ?per2))
  (test (neq ?rem1 ?rem2))
  =>
  (retract ?rem1)
  (modify ?rem2 (certainty (/ (- (* 100 (+ ?per1 ?per2)) (* ?per1 ?per2)) 100))))

;;; --- wine.clp, lignes 135-186 ---
(defmodule RULES (import MAIN ?ALL) (export ?ALL))

(deftemplate RULES::rule
  (slot certainty (default 100.0))
  (multislot if)
  (multislot then))

(defrule RULES::throw-away-ands-in-antecedent
  ?f <- (rule (if and $?rest))
  =>
  (modify ?f (if ?rest)))

(defrule RULES::throw-away-ands-in-consequent
  ?f <- (rule (then and $?rest))
  =>
  (modify ?f (then ?rest)))

(defrule RULES::remove-is-condition-when-satisfied
  ?f <- (rule (certainty ?c1) 
              (if ?attribute is ?value $?rest))
  (attribute (name ?attribute) 
             (value ?value) 
             (certainty ?c2))
  =>
  (modify ?f (certainty (min ?c1 ?c2)) (if ?rest)))

(defrule RULES::remove-is-not-condition-when-satisfied
  ?f <- (rule (certainty ?c1) 
              (if ?attribute is-not ?value $?rest))
  (attribute (name ?attribute) (value ~?value) (certainty ?c2))
  =>
  (modify ?f (certainty (min ?c1 ?c2)) (if ?rest)))

(defrule RULES::perform-rule-consequent-with-certainty
  ?f <- (rule (certainty ?c1) 
              (if) 
              (then ?attribute is ?value with certainty ?c2 $?rest))
  =>
  (modify ?f (then ?rest))
  (assert (attribute (name ?attribute) 
                     (value ?value)
                     (certainty (/ (* ?c1 ?c2) 100)))))

(defrule RULES::perform-rule-consequent-without-certainty
  ?f <- (rule (certainty ?c1)
              (if)
              (then ?attribute is ?value $?rest))
  (test (or (eq (length$ ?rest) 0)
            (neq (nth$ 1 ?rest) with)))
  =>
  (modify ?f (then ?rest))
  (assert (attribute (name ?attribute) (value ?value) (certainty ?c1))))
