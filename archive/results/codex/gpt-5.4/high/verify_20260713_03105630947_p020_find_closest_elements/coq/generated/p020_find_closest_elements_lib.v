Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Permutation.
Require Import String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic CommonAssertion FloatLib.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope list.
Require Import String.
Local Open Scope string.

Import naive_C_Rules.
Local Open Scope sac.

Fixpoint store_fp32_array (p : addr) (l : list fp32) : Assertion :=
  match l with
  | nil => emp
  | x :: xs => p # Float |-> x ** store_fp32_array (p + sizeof(FLOAT)) xs
  end.

Definition fp32_abs (x : fp32) : fp32 :=
  match fp32_compare x fp32_zero with
  | Some Lt => fp32_neg x
  | _ => x
  end.

Definition fp32_abs_diff (x y : fp32) : fp32 :=
  fp32_abs (fp32_sub x y).

Definition outer_domain (n i p q : Z) : Prop :=
  (p = 0 /\ q = 1) \/
  (0 <= p /\ p < i /\ p < q /\ q < n).

Definition inner_domain (n i j p q : Z) : Prop :=
  outer_domain n i p q \/
  (p = i /\ i + 1 <= q /\ q < j /\ q < n).

Definition all_pairs_domain (n p q : Z) : Prop :=
  0 <= p /\ p < q /\ q < n.

Definition best_pair_under
    (l : list fp32) (dom : Z -> Z -> Prop) (x y : fp32) : Prop :=
  exists p q,
    dom p q /\
    x = Znth p l fp32_zero /\
    y = Znth q l fp32_zero /\
    (forall p' q',
        dom p' q' ->
        fp32_le
          (fp32_abs_diff x y)
          (fp32_abs_diff (Znth p' l fp32_zero) (Znth q' l fp32_zero))).

Definition outer_best_pair (l : list fp32) (i : Z) (x y : fp32) : Prop :=
  best_pair_under l (outer_domain (Zlength l) i) x y.

Definition inner_best_pair (l : list fp32) (i j : Z) (x y : fp32) : Prop :=
  best_pair_under l (inner_domain (Zlength l) i j) x y.

Definition ordered_closest_pair (l : list fp32) (x y : fp32) : Prop :=
  fp32_le x y /\
  best_pair_under l (all_pairs_domain (Zlength l)) x y.
