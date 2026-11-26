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
From SimpleC.EE.CAV.verify_20260705_00235413460_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2 : p073_smallest_change_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hbound : 2 * i < Zlength lv) by lia.
      specialize (H4 i H5 Hbound).
      destruct H4 as [_ Hinc].
      rewrite <- H8 in Hinc.
      lia.
    + dump_pre_spatial.
      assert (Hbound : 2 * i < Zlength lv) by lia.
      specialize (H4 i H5 Hbound).
      destruct H4 as [_ Hinc].
      rewrite <- H8 in Hinc.
      lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_3_1 : p073_smallest_change_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite H5.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
        (rewrite Z2Nat.inj_add by lia; simpl; lia).
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite H1.
      destruct (Z.eqb_spec (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)).
      * contradiction.
      * lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_3_2 : p073_smallest_change_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite H8.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
        (rewrite Z2Nat.inj_add by lia; simpl; lia).
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite H3.
      destruct (Z.eqb_spec (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)).
      * lia.
      * contradiction.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_5 : p073_smallest_change_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      apply Z.quot_unique with (r := arr_size_pre - 2 * i).
      * lia.
      * lia.
      * lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    rewrite H4, H3.
    rewrite Z.quot_div_nonneg by lia.
    rewrite H1.
    reflexivity.
Qed.
