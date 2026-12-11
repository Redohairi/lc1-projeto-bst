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

(* Lema auxiliar necessário para a Questão 8 (enunciado da Questão 6) *)

Lemma ForallT_remove_min :
  forall (V : Type) (P : key -> V -> Prop) (l r t' : tree V) (k m : key) (v w : V),
    ForallT P (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    P m w /\ ForallT P t'.
Proof.
  (* Indução sobre l, o argumento em que remove_min é recursiva.
     r, t', k, m, v, w ficam generalizados, pois mudam na chamada recursiva. *)
  intros V P l.
  induction l as [| ll IHll lk lv lr IHlr]; intros r t' k m v w HP Hrm.
  - (* l = E: remove_min E k v r = (k, v, r), logo m = k, w = v e t' = r *)
    simpl in Hrm. inversion Hrm; subst.
    simpl in HP. destruct HP as [Hkv [_ HPr]].
    split; [exact Hkv | exact HPr].
  - (* l = T ll lk lv lr *)
    simpl in Hrm.
    destruct (remove_min ll lk lv lr) as [[m0 w0] l'] eqn:Hrm0.
    (* agora m = m0, w = w0 e t' = T l' k v r *)
    inversion Hrm; subst.
    simpl in HP. destruct HP as [Hkv [HPl HPr]].
    (* Hipótese de indução sobre a subárvore esquerda T ll lk lv lr: *)
    destruct (IHll lr l' lk m lv w HPl Hrm0) as [Hmw HPl'].
    split.
    + (* o par removido veio de l, que satisfaz P *)
      exact Hmw.
    + (* T l' k v r: raiz e r inalterados, l' pela hipótese de indução *)
      simpl. split; [exact Hkv | split; [exact HPl' | exact HPr]].
Qed.

(* ================================================================= *)
(* 2.5.3 Questão 8                                                   *)
(* ================================================================= *)

Lemma ForallT_delete : forall (V : Type) (P : key -> V -> Prop) (k : key) (t : tree V),
    ForallT P t -> ForallT P (delete k t).
Proof.
  intros V P k t HP.
  induction t as [| l IHl y v r IHr].
  - (* t = E: delete k E = E *)
    simpl. exact I.
  - (* t = T l y v r *)
    simpl in HP. destruct HP as [Hyv [HPl HPr]].
    simpl.
    bdestruct (k <? y).
    + (* k < y: remove à esquerda *)
      simpl. split; [exact Hyv | split; [apply IHl; exact HPl | exact HPr]].
    + bdestruct (k >? y).
      * (* k > y: remove à direita *)
        simpl. split; [exact Hyv | split; [exact HPl | apply IHr; exact HPr]].
      * (* k = y: remove a raiz *)
        destruct r as [| rl rk rv rr].
        -- (* r = E: o resultado é l *)
           exact HPl.
        -- (* r não vazia: a raiz vira o mínimo (m, w) de r *)
           destruct (remove_min rl rk rv rr) as [[m w] r'] eqn:Hrm.
           (* Questão 6: (m, w) e r' satisfazem P *)
           destruct (ForallT_remove_min V P rl rr r' rk m rv w HPr Hrm) as [Hmw HPr'].
           simpl. split; [exact Hmw | split; [exact HPl | exact HPr']].
Qed.
