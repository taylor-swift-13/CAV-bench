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
From SimpleC.EE.CAV.verify_20260620_2000318121_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Require Import p096_count_up_to_helper.
Local Open Scope sac.

Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process; entailer!.
  pose proof (count_up_to_state_Znth_prime i output_l j H10 ltac:(lia)) as Hz.
  replace (j - 0) with j by lia.
  lia.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process; entailer!.
  pose proof (count_up_to_state_Znth_prime i output_l j H11 ltac:(lia)) as Hz.
  replace (j - 0) with j by lia.
  lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  entailer!.
  - rewrite IntArray.seg_empty.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
    entailer!.
  - apply count_up_to_state_nil_2.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  apply prime_test_state_init.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_1 : p096_count_up_to_entail_wit_3_1.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  replace (j - 0) with j in * by lia.
  apply (prime_test_state_step_zero i output_l_2 j isp).
  - lia.
  - pose proof (count_up_to_state_Znth_prime i output_l_2 j H12 ltac:(lia)) as Hz.
    rewrite Z.quot_div_nonneg in H0 by lia.
    exact H0.
  - pose proof (count_up_to_state_Znth_prime i output_l_2 j H12 ltac:(lia)) as Hz.
    rewrite Z.rem_mod_nonneg in H by lia.
    exact H.
  - exact H13.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_2 : p096_count_up_to_entail_wit_3_2.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  replace (j - 0) with j in * by lia.
  apply (prime_test_state_step_keep i output_l_2 j isp).
  - lia.
  - pose proof (count_up_to_state_Znth_prime i output_l_2 j H12 ltac:(lia)) as Hz.
    rewrite Z.rem_mod_nonneg in H by lia.
    exact H.
  - exact H13.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_1 : p096_count_up_to_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (cons i nil)).
  entailer!.
  - apply count_up_to_state_empty_append; try assumption; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_2 : p096_count_up_to_entail_wit_4_2.
Proof.
  pre_process.
  Exists (output_l_2 ++ (cons i nil)).
  entailer!.
  - apply count_up_to_state_append_prime; [exact H11|].
    replace (j - 0) with j in H by lia.
    pose proof (count_up_to_state_Znth_prime i output_l_2 j H11 ltac:(lia)) as Hz.
    rewrite Z.quot_div_nonneg in H by lia.
    eapply prime_test_state_stop_prime; eauto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_3 : p096_count_up_to_entail_wit_4_3.
Proof.
  pre_process.
  Exists (output_l_2 ++ (cons i nil)).
  entailer!.
  - apply count_up_to_state_append_prime; [exact H10|].
    eapply prime_test_state_done_prime; eauto.
    rewrite <- H3; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_4 : p096_count_up_to_entail_wit_4_4.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  subst isp.
  apply count_up_to_state_skip_not_prime; [exact H11|].
  eapply prime_test_state_zero_not_prime; eauto.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_5 : p096_count_up_to_entail_wit_4_5.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  subst isp.
  apply count_up_to_state_skip_not_prime; [exact H10|].
  eapply prime_test_state_zero_not_prime; eauto.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Proof.
  pre_process.
  Exists retval_2 (@nil Z) 0.
  entailer!.
  - rewrite IntArray.seg_empty.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
    entailer!.
  - apply problem_96_spec_nil_le_2; lia.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_2 : p096_count_up_to_return_wit_2.
Proof.
  unfold p096_count_up_to_return_wit_2.
  intros n_pre data_2 output_l_2 output_size_2 i out.
  Intros_p Hi_ge.
  Intros_p Hout.
  Intros_p Hi2.
  Intros_p Hi_le.
  Intros_p Hlen.
  Intros_p Houtsz_nonneg.
  Intros_p Houtsz_le.
  Intros_p Hstate.
  Exists data_2 output_l_2 output_size_2.
  entailer!.
  apply count_up_to_state_to_problem_96_spec.
  replace n_pre with i by lia.
  exact Hstate.
Qed.
