Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.CAV.verify_20260615_02473218473_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal p016_count_distinct_characters_lib.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p016_count_distinct_characters_safety_wit_25 :
  p016_count_distinct_characters_safety_wit_25.
Proof.
  pre_process.
  assert (Hi_nonneg : 0 <= i) by lia.
  pose proof
    (p016_count_distinct_characters_lib.count_distinct_lower_upto_bound i l Hi_nonneg)
    as Hbound.
  assert (Hcount_nonneg : 0 <= count).
  {
    lazymatch goal with
    | Hcount_eq : count = p016_count_distinct_characters.count_distinct_lower_upto i l |- _ =>
        rewrite Hcount_eq; exact (proj1 Hbound)
    end.
  }
  assert (Hcount_le : count <= i).
  {
    lazymatch goal with
    | Hcount_eq : count = p016_count_distinct_characters.count_distinct_lower_upto i l |- _ =>
        rewrite Hcount_eq; exact (proj2 Hbound)
    end.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial. lia.
Qed.
