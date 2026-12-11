From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Strings.String.
Notation "x >? y" := (y <? x) (at level 70, no associativity).

Definition key := nat.

Inductive tree (V : Type) : Type :=
| E
| T (l : tree V) (k : key) (v : V) (r : tree V).

Arguments E {V}.
Arguments T {V}.

Definition empty_tree {V : Type} : tree V := E.

Fixpoint lookup {V : Type} (d : V) (x : key) (t : tree V) : V :=
  match t with
  | E => d
  | T l y v r =>
      if x <? y then lookup d x l
      else if x >? y then lookup d x r
      else v
  end.

Fixpoint insert {V : Type} (x : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y v' r =>
      if x <? y then T (insert x v l) y v' r
      else if x >? y then T l y v' (insert x v r)
      else T l x v r
  end.

(* Instanciação da tática bdestruct para análise de comparações booleanas *)
Lemma eqb_reflect : forall x y, reflect (x = y) (x =? y).
Proof.
  intros x y. apply iff_reflect. symmetry. apply Nat.eqb_eq.
Qed.

Lemma ltb_reflect : forall x y, reflect (x < y) (x <? y).
Proof.
  intros x y. apply iff_reflect. symmetry. apply Nat.ltb_lt.
Qed.

Lemma leb_reflect : forall x y, reflect (x <= y) (x <=? y).
Proof.
  intros x y. apply iff_reflect. symmetry. apply Nat.leb_le.
Qed.

Hint Resolve ltb_reflect leb_reflect eqb_reflect : bdestruct.

Ltac bdestruct X :=
  let H := fresh in let e := fresh "e" in
   evar (e: Prop);
   assert (H: reflect e X); subst e;
    [eauto with bdestruct
    | destruct H as [H|H];
       [ | try first [apply not_lt in H | apply not_le in H]]].

(* ================================================================= *)
(* 2.4.1 Questão 4                                                   *)
(* ================================================================= *)

Theorem lookup_insert_neq:
  forall (V : Type) (t : tree V) (d : V) (k k' : key) (v : V),
   k <> k' -> lookup d k' (insert k v t) = lookup d k' t.
Proof.
  intros V t d k k' v Hneq.
  induction t as [| l IHl y v' r IHr].
  - simpl.
    bdestruct (k' <? k); bdestruct (k <? k'); try lia; reflexivity.
  - simpl.
    bdestruct (k <? y); bdestruct (y <? k);
    bdestruct (k' <? y); bdestruct (y <? k');
    simpl;
    repeat match goal with
    | |- context [?a <? ?b] => bdestruct (a <? b)
    end;
    try apply IHl;
    try apply IHr;
    try reflexivity;
    try lia.
Qed.