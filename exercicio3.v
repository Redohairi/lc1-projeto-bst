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

Inductive BST {V : Type} : tree V -> Prop :=
| BST_E : BST E
| BST_T : forall l x v r,
    ForallT (fun y _ => y < x) l ->
    ForallT (fun y _ => y > x) r ->
    BST l ->
    BST r ->
    BST (T l x v r).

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

(* Lema auxiliar necessário para a Questão 3 (enunciado da Questão 2) *)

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

(* ================================================================= *)
(* 2.3.3 Questão 3                                                   *)
(* ================================================================= *)

Theorem insert_BST : forall (V : Type) (k : key) (v : V) (t : tree V),
    BST t -> BST (insert k v t).
Proof.
  intros V k v t Hbst.
  induction Hbst as [| l x v' r Hlt Hgt Hbst_l IHl Hbst_r IHr].
  - (* BST_E: insert k v E = T E k v E *)
    simpl. apply BST_T.
    + exact I.
    + exact I.
    + apply BST_E.
    + apply BST_E.
  - (* BST_T: t = T l x v' r *)
    simpl.
    bdestruct (k <? x).
    + (* k < x: resultado é T (insert k v l) x v' r *)
      apply BST_T.
      * apply ForallT_insert.
        -- exact Hlt.
        -- simpl. lia.
      * exact Hgt.
      * exact IHl.
      * exact Hbst_r.
    + bdestruct (k >? x).
      * (* k > x: resultado é T l x v' (insert k v r) *)
        apply BST_T.
        -- exact Hlt.
        -- apply ForallT_insert.
           ++ exact Hgt.
           ++ simpl. lia.
        -- exact Hbst_l.
        -- exact IHr.
      * (* k = x: resultado é T l k v r, mesmas subárvores *)
        assert (Heq : k = x) by lia.
        subst x.
        apply BST_T.
        -- exact Hlt.
        -- exact Hgt.
        -- exact Hbst_l.
        -- exact Hbst_r.
Qed.
