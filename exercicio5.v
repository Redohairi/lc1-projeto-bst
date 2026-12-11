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

Fixpoint bound {V : Type} (x : key) (t : tree V) :=
  match t with
  | E => false
  | T l y v r =>
      if x <? y then bound x l
      else if x >? y then bound x r
      else true
  end.

Fixpoint lookup {V : Type} (d : V) (x : key) (t : tree V) : V :=
  match t with
  | E => d
  | T l y v r =>
      if x <? y then lookup d x l
      else if x >? y then lookup d x r
      else v
  end.

(* Instanciação da tática bdestruct *)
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
(* 2.4.2 Questão 5                                                   *)
(* ================================================================= *)

Theorem bound_default :
  forall (V : Type) (k : key) (d : V) (t : tree V),
    bound k t = false ->
    lookup d k t = d.
Proof.
  intros V k d t.
  (* A hipótese bound k t = false fica no objetivo, para que o
     bdestruct reescreva as comparações em bound e em lookup ao mesmo tempo. *)
  induction t as [| l IHl y v r IHr]; simpl.
  - (* t = E: lookup d k E = d por definição *)
    intros _. reflexivity.
  - (* t = T l y v r *)
    bdestruct (k <? y).
    + (* k < y: bound e lookup descem à esquerda *)
      exact IHl.
    + bdestruct (k >? y).
      * (* k > y: bound e lookup descem à direita *)
        exact IHr.
      * (* k = y: bound devolve true, contradizendo a hipótese *)
        intros Hb. discriminate Hb.
Qed.
