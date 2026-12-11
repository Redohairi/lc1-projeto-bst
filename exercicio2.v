(* Logica Computacional 1 - UnB - 2026/2
   Projeto BST - Joao Pedro - Questao 2 (ForallT_insert). *)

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

Fixpoint insert {V : Type} (x : key) (v : V)
    (t : tree V) : tree V :=
  match t with
  | E => T E x v E
  | T l y vy r =>
      if Nat.ltb x y then T (insert x v l) y vy r
      else if Nat.ltb y x then T l y vy (insert x v r)
      else T l x v r
  end.

(* ================================================================= *)
(* 2.3.2 Questao 2                                                   *)
(* ================================================================= *)

Lemma ForallT_insert : forall (V : Type)
    (P : key -> V -> Prop) (t : tree V),
    ForallT P t -> forall (k : key) (v : V),
    P k v -> ForallT P (insert k v t).
Proof.
  intros V P t.
  induction t as [| l IHl y vy r IHr];
    intros Hall k v Hkv.
  - cbn [insert ForallT].
    split.
    + exact Hkv.
    + split; exact I.
  - cbn [ForallT] in Hall.
    destruct Hall as [Hy [Hl Hr]].
    cbn [insert].
    destruct (Nat.ltb k y) eqn:Hlt.
    + cbn [ForallT].
      split.
      * exact Hy.
      * split.
        -- apply IHl; assumption.
        -- exact Hr.
    + destruct (Nat.ltb y k) eqn:Hgt.
      * cbn [ForallT].
        split.
        -- exact Hy.
        -- split.
           ++ exact Hl.
           ++ apply IHr; assumption.
      * cbn [ForallT].
        split.
        -- exact Hkv.
        -- split; assumption.
Qed.
