Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260713_08073126513_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p075_is_multiply_prime_entail_wit_3 : p075_is_multiply_prime_entail_wit_3.
Proof.
  right.
  pre_process.
  entailer!.
  - apply (Z.quot_le_lower_bound a i 0); lia.
  - assert (0 <= a ÷ i) by (apply (Z.quot_le_lower_bound a i 0); lia).
    assert (a ÷ i < a).
    { apply (Z.quot_lt_upper_bound a i a); nia. }
    lia.
Qed.
