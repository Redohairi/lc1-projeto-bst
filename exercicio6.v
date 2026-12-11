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

(* ================================================================= *)
(* 2.5.1 Questão 6                                                   *)
(* ================================================================= *)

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
