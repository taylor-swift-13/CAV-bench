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
From SimpleC.EE.CAV.verify_20260614_02110922507_p146_specialFilter Require Import p146_specialFilter_goal.
From SimpleC.EE.CAV.verify_20260614_02110922507_p146_specialFilter Require Import p146_specialFilter_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try lia; try auto; try apply special_filter_prefix_zero.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply first_digit_state_init. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (0 <= Znth i input_l 0 % 10 < 10) by (apply Z.rem_bound_pos; lia).
      lia.
    + dump_pre_spatial.
      assert (0 <= Znth i input_l 0 % 10 < 10) by (apply Z.rem_bound_pos; lia).
      lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Z.quot_div_nonneg by lia.
      apply first_digit_state_step; try lia; auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4 : p146_specialFilter_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (first_digit_state_nonneg _ _ H10).
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_1 : p146_specialFilter_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      eapply special_filter_prefix_step_true; try lia; [exact H17 |].
      exact (special_number_true_from_state_rem (Znth i input_l 0) first last
        H10 (conj H11 H12) H13 H14 (conj H15 H16) H0 H).
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_2 : p146_specialFilter_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try lia; try auto;
      try (
        eapply special_filter_prefix_step_false; try lia; [exact H16 |];
        exact (special_number_false_from_first_rem (Znth i input_l 0) first last
          H9 (conj H10 H11) H12 H13 (conj H14 H15) H)
      ).
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_3 : p146_specialFilter_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try lia; try auto;
      try (
        eapply special_filter_prefix_step_false; try lia; [exact H17 |];
        exact (special_number_false_from_last_rem (Znth i input_l 0) first last
          H10 (conj H11 H12) H13 H14 (conj H15 H16) H)
      ).
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try lia; try auto;
      try (
        eapply special_filter_prefix_step_false; try lia; [exact H10 |];
        apply special_number_false_from_small;
        lia
      ).
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_8 : p146_specialFilter_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try lia; try auto;
      try (
        assert (i = nums_size_pre) by lia;
        subst i;
        auto
      ).
Qed.

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - dump_pre_spatial.
    rewrite H1 in H7.
    exact (special_filter_prefix_full _ _ H7).
Qed.
