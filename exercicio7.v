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

Fixpoint remove_min {V : Type} (l : tree V) (k : key) (v : V) (r : tree V)
  : key * V * tree V :=
  match l with
  | E => (k, v, r)
  | T ll lk lv lr =>
      let '(m, w, l') := remove_min ll lk lv lr in
      (m, w, T l' k v r)
  end.

(* Lemas auxiliares necessários para a Questão 7 *)

Lemma ForallT_impl : forall (V : Type) (P Q : key -> V -> Prop) (t : tree V),
    (forall k v, P k v -> Q k v) ->
    ForallT P t ->
    ForallT Q t.
Proof.
  intros V P Q t Himpl HP.
  induction t as [| l IHl k v r IHr].
  - simpl. exact I.
  - simpl in *. destruct HP as [Hkv [HPl HPr]].
    split; [apply Himpl; exact Hkv | split; [apply IHl; exact HPl | apply IHr; exact HPr]].
Qed.

(* Enunciado da Questão 6 *)
Lemma ForallT_remove_min :
  forall (V : Type) (P : key -> V -> Prop) (l r t' : tree V) (k m : key) (v w : V),
    ForallT P (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    P m w /\ ForallT P t'.
Proof.
  intros V P l.
  induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m v w HP Hrm.
  - simpl in Hrm. inversion Hrm; subst.
    simpl in HP. destruct HP as [Hkv [_ HPr]].
    split; [exact Hkv | exact HPr].
  - simpl in Hrm.
    destruct (remove_min ll lk lv lr) as [[m0 w0] l'] eqn:Hrm0.
    inversion Hrm; subst.
    simpl in HP. destruct HP as [Hkv [HPl HPr]].
    destruct (IHll lr l' lk m lv w HPl Hrm0) as [Hmw HPl'].
    split.
    + exact Hmw.
    + simpl. split; [exact Hkv | split; [exact HPl' | exact HPr]].
Qed.

(* ================================================================= *)
(* 2.5.2 Questão 7                                                   *)
(* ================================================================= *)

Lemma remove_min_BST :
  forall (V : Type) (l r t' : tree V) (k m : key) (v w : V),
    BST (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    BST t' /\ ForallT (fun y _ => y > m) t'.
Proof.
  (* Indução sobre l, o argumento em que remove_min é recursiva.
     r, t', k, m, v, w ficam generalizados (não introduzidos),
     pois mudam na chamada recursiva. *)
  intros V l.
  induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m v w Hbst Hrm.
  - (* l = E: remove_min E k v r = (k, v, r), logo m = k e t' = r *)
    simpl in Hrm. inversion Hrm; subst.
    inversion Hbst; subst.
    (* BST r e ForallT (> k) r vêm direto de BST (T E k v r) *)
    split; assumption.
  - (* l = T ll lk lv lr *)
    simpl in Hrm.
    destruct (remove_min ll lk lv lr) as [[m0 w0] l'] eqn:Hrm0.
    (* agora m = m0, w = w0 e t' = T l' k v r *)
    inversion Hrm; subst.
    inversion Hbst as [| l0 x0 v0 r0 Hlt Hgt Hbst_l Hbst_r]; subst.
    (* Hipótese de indução sobre a subárvore esquerda: *)
    destruct (IHll lr l' lk m lv w Hbst_l Hrm0) as [Hbst_l' Hgt_l'].
    (* Questão 6 com P := (< k): m < k e todas as chaves de l' são < k *)
    destruct (ForallT_remove_min V (fun y _ => y < k) ll lr l' lk m lv w Hlt Hrm0)
      as [Hm_lt_k Hlt_l'].
    simpl in Hm_lt_k.
    split.
    + (* BST (T l' k v r) *)
      apply BST_T.
      * exact Hlt_l'.
      * exact Hgt.
      * exact Hbst_l'.
      * exact Hbst_r.
    + (* todas as chaves de T l' k v r são > m *)
      simpl. split.
      * (* raiz: k > m *)
        lia.
      * split.
        -- (* l': hipótese de indução *)
           exact Hgt_l'.
        -- (* r: chaves > k e k > m, logo > m (transitividade) *)
           apply ForallT_impl with (P := fun y _ => y > k).
           ++ intros y vy Hy. lia.
           ++ exact Hgt.
Qed.
