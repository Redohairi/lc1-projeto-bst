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

Fixpoint ForallT {V : Type} (P : key -> V -> Prop) (t : tree V) : Prop :=
  match t with
  | E => True
  | T l k v r => P k v /\ ForallT P l /\ ForallT P r
  end.

Fixpoint insert {V : Type} (x : key) (v : V) (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y v' r =>
      if x <? y then T (insert x v l) y v' r
      else if x >? y then T l y v' (insert x v r)
      else T l x v r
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
(* 2.3.2 Questão 2                                                   *)
(* ================================================================= *)

Lemma ForallT_insert : forall (V : Type) (P : key -> V -> Prop) (t : tree V),
    ForallT P t -> forall (k : key) (v : V),
      P k v -> ForallT P (insert k v t).
Proof.
  intros V P t HP k v Hkv.
  induction t as [| l IHl y v' r IHr].
  - (* t = E: insert gera T E k v E *)
    simpl. split; [exact Hkv | split; exact I].
  - (* t = T l y v' r *)
    simpl in HP. destruct HP as [Hyv [HPl HPr]].
    simpl.
    bdestruct (k <? y).
    + (* k < y: insere à esquerda *)
      simpl. split; [exact Hyv | split; [apply IHl; exact HPl | exact HPr]].
    + bdestruct (k >? y).
      * (* k > y: insere à direita *)
        simpl. split; [exact Hyv | split; [exact HPl | apply IHr; exact HPr]].
      * (* k = y: só troca o par da raiz por (k, v) *)
        simpl. split; [exact Hkv | split; [exact HPl | exact HPr]].
Qed.
