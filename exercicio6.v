(* Logica Computacional 1 - UnB - 2026/2
   Projeto BST - Joao Pedro - Questao 6 (ForallT_remove_min). *)

From Stdlib Require Import Arith.PeanoNat.

Definition key := nat.

Inductive tree (V : Type) : Type :=
| E
| T (l : tree V) (k : key) (v : V) (r : tree V).
Arguments E {V}.
Arguments T {V} _ _ _ _.

Fixpoint ForallT {V : Type} (P : key -> V -> Prop)
    (t : tree V) : Prop :=
  match t with
  | E => True
  | T l k v r => P k v /\ ForallT P l /\ ForallT P r
  end.

Fixpoint remove_min {V : Type} (l : tree V) (k : key)
    (v : V) (r : tree V) : key * V * tree V :=
  match l with
  | E => (k, v, r)
  | T ll lk lv lr =>
      let '(m, w, l') := remove_min ll lk lv lr in
      (m, w, T l' k v r)
  end.

(* ================================================================= *)
(* 2.5.1 Questao 6                                                   *)
(* ================================================================= *)

Lemma ForallT_remove_min : forall (V : Type)
    (P : key -> V -> Prop) (l r t' : tree V)
    (k m : key) (v w : V),
    ForallT P (T l k v r) ->
    remove_min l k v r = (m, w, t') ->
    P m w /\ ForallT P t'.
Proof.
  intros V P l.
  induction l as [| ll IHll lk lv lr IHlr];
    intros r t' k m v w Hall Hrm.
  - cbn [remove_min] in Hrm.
    inversion Hrm; subst.
    cbn [ForallT] in Hall.
    destruct Hall as [Hkv [_ Hr]].
    split; assumption.
  - cbn [ForallT] in Hall.
    destruct Hall as [Hkv [Hl Hr]].
    cbn [remove_min] in Hrm.
    destruct (remove_min ll lk lv lr)
      as [[m0 w0] l'] eqn:Hrec.
    pose proof
      (IHll lr l' lk m0 lv w0 Hl Hrec) as Haux.
    inversion Hrm; subst.
    destruct Haux as [Hm Hl'].
    split.
    + exact Hm.
    + cbn [ForallT].
      split.
      * exact Hkv.
      * split; assumption.
Qed.
