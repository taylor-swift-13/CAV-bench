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
From SimpleC.EE.CAV.verify_20260613_15303922881_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (H2i : 2 * i < Zlength lv) by lia.
    assert (Hspec : INT_MIN <= count_half_mismatches_upto i lv <= INT_MAX /\
                    INT_MIN <= count_half_mismatches_upto i lv + 1 <= INT_MAX).
    { apply H7; lia. }
    lia.
  - dump_pre_spatial.
    assert (H2i : 2 * i < Zlength lv) by lia.
    assert (Hspec : INT_MIN <= count_half_mismatches_upto i lv <= INT_MAX /\
                    INT_MIN <= count_half_mismatches_upto i lv + 1 <= INT_MAX).
    { apply H7; lia. }
    lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H6.
      unfold count_half_mismatches_upto in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite !Z2Nat.id in * by lia.
      rewrite <- H1.
      destruct (Z.eqb_spec (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)).
      { exfalso. apply H. exact e. }
      { lia. }
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H6.
      unfold count_half_mismatches_upto in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite !Z2Nat.id in * by lia.
      rewrite <- H1.
      destruct (Z.eqb_spec (Znth i lv 0) (Znth (arr_size_pre - 1 - i) lv 0)).
      { lia. }
      { exfalso. apply n. exact H. }
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = Zlength lv / 2).
  { apply Z.div_unique with (r := Zlength lv - 2 * i); lia. }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_73_spec.
    rewrite Hi in H5.
    exact H5.
Qed.
