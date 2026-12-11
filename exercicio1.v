From Stdlib Require Import Arith.Arith.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Strings.String.

(* Nota: Caso use uma versão anterior ao Rocq 9 (Coq 8.x), substitua as 4 linhas acima por:
   Require Import Coq.Arith.Arith.
   Require Import Coq.Bool.Bool.
   Require Import Coq.micromega.Lia.
   Require Import Coq.Strings.String.
*)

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

(* ================================================================= *)
(* 2.3.1 Questão 1                                                   *)
(* ================================================================= *)

Theorem empty_tree_BST : forall (V : Type),
    BST (@empty_tree V).
Proof.
  intros V.
  unfold empty_tree.
  apply BST_E.
Qed.