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

Fixpoint delete {V : Type} (x : key) (t : tree V) : tree V :=
  match t with
  | E => E
  | T l y v r =>
      if x <? y then T (delete x l) y v r
      else if x >? y then T l y v (delete x r)
      else match r with
           | E => l
           | T rl rk rv rr =>
               let '(m, w, r') := remove_min rl rk rv rr in
               T l m w r'
           end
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

(* Lemas auxiliares necessários para a Questão 9 *)

Lemma ForallT_impl: forall (V : Type) (P Q : key -> V -> Prop) (t : tree V),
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

Lemma ForallT_remove_min:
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
    apply IHll with (r := lr) (t' := l') (k := lk) (m := m) (v := lv) (w := w) in HPl; [| exact Hrm0].
    destruct HPl as [Hmw HPl'].
    split.
    + exact Hmw.
    + simpl. auto.
Qed.

Lemma remove_min_BST:
  forall (V : Type) (l r t' : tree V) (k m : key) (v w : V),
    BST (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    BST t' /\ ForallT (fun y _ => y > m) t'.
Proof.
  intros V l.
  induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m v w Hbst Hrm.
  - simpl in Hrm. inversion Hrm; subst.
    inversion Hbst; subst.
    split; assumption.
  - simpl in Hrm.
    destruct (remove_min ll lk lv lr) as [[m0 w0] l'] eqn:Hrm0.
    inversion Hrm; subst.
    inversion Hbst; subst.
    assert (Hbst_l : BST (T ll lk lv lr)) by assumption.
    apply IHll with (r := lr) (t' := l') (k := lk) (m := m) (v := lv) (w := w) in Hbst_l; [| exact Hrm0].
    destruct Hbst_l as [Hbst_l' Hgt_m_l'].
    assert (Hlt_k_l : ForallT (fun y _ => y < k) (T ll lk lv lr)) by assumption.
    pose proof (ForallT_remove_min V (fun y _ => y < k) ll lr l' lk m lv w Hlt_k_l Hrm0) as [Hm_lt_k Hlt_l'].
    split.
    + apply BST_T.
      * exact Hlt_l'.
      * assumption.
      * exact Hbst_l'.
      * assumption.
    + simpl. split.
      * exact Hm_lt_k.
      * split.
        -- exact Hgt_m_l'.
        -- apply ForallT_impl with (P := fun y _ => y > k).
           ++ intros y vy Hy. lia.
           ++ assumption.
Qed.

Lemma ForallT_delete:
  forall (V : Type) (P : key -> V -> Prop) (k : key) (t : tree V),
    ForallT P t -> ForallT P (delete k t).
Proof.
  intros V P k t HP.
  induction t as [| l IHl y v r IHr].
  - simpl. exact I.
  - simpl in *. destruct HP as [Hyv [HPl HPr]].
    bdestruct (k <? y).
    + simpl. auto.
    + bdestruct (k >? y).
      * simpl. auto.
      * destruct r as [| rl rk rv rr].
        -- exact HPl.
        -- destruct (remove_min rl rk rv rr) as [[m w] r'] eqn:Hrm.
           pose proof (ForallT_remove_min V P rl rr r' rk m rv w HPr Hrm) as [Hmw HPr'].
           simpl. auto.
Qed.

(* ================================================================= *)
(* 2.5.4 Questão 9                                                   *)
(* ================================================================= *)

Theorem delete_BST: forall (V : Type) (k : key) (t : tree V),
    BST t -> BST (delete k t).
Proof.
  intros V k t Hbst.
  induction Hbst as [| l x v r Hlt Hgt Hbst_l IHl Hbst_r IHr].
  - simpl. apply BST_E.
  - simpl.
    bdestruct (k <? x).
    + apply BST_T.
      * apply ForallT_delete. exact Hlt.
      * exact Hgt.
      * exact IHl.
      * exact Hbst_r.
    + bdestruct (k >? x).
      * apply BST_T.
        -- exact Hlt.
        -- apply ForallT_delete. exact Hgt.
        -- exact Hbst_l.
        -- exact IHr.
      * assert (Heq : k = x) by lia.
        destruct r as [| rl rk rv rr] eqn:Hr.
        -- exact Hbst_l.
        -- destruct (remove_min rl rk rv rr) as [[m w] r'] eqn:Hrm.
           pose proof (remove_min_BST V rl rr r' rk m rv w Hbst_r Hrm) as [Hbst_r' Hgt_m].
           apply BST_T.
           ++ apply ForallT_impl with (P := fun y _ => y < x).
              ** intros y vy Hy.
                 pose proof (ForallT_remove_min V (fun y0 _ => y0 > x) rl rr r' rk m rv w Hgt Hrm) as [Hm _].
                 lia.
              ** exact Hlt.
           ++ exact Hgt_m.
           ++ exact Hbst_l.
           ++ exact Hbst_r'.
Qed.