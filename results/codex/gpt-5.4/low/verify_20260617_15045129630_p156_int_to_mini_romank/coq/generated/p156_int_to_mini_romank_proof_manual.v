Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_15045129630_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p156_int_to_mini_romank.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof.
  pre_process.
  assert (digit_pre = 9) by lia.
  subst digit_pre.
  Exists (cons one_pre (cons ten_pre nil)).
  unfold roman_digit, roman_digit_list.
  simpl.
  rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))).
  unfold roman_digit, roman_digit_list.
  simpl.
  repeat rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 3 + 1) with (pos_pre + 4) by lia.
  replace (pos_pre + 1 + 1 + 1 + 1) with (pos_pre + 4) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit, roman_digit_list.
  simpl.
  repeat rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
  replace (pos_pre + 1 + 1 + 1) with (pos_pre + 3) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons five_pre (cons one_pre nil)).
  unfold roman_digit, roman_digit_list.
  simpl.
  rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons five_pre nil).
  unfold roman_digit, roman_digit_list.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons one_pre (cons five_pre nil)).
  unfold roman_digit, roman_digit_list.
  simpl.
  rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons one_pre (cons one_pre (cons one_pre nil))).
  unfold roman_digit, roman_digit_list.
  simpl.
  repeat rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
  replace (pos_pre + 1 + 1 + 1) with (pos_pre + 3) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons one_pre (cons one_pre nil)).
  unfold roman_digit, roman_digit_list.
  simpl.
  rewrite <- app_assoc.
  simpl.
  replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof.
  pre_process.
  subst digit_pre.
  Exists (cons one_pre nil).
  unfold roman_digit, roman_digit_list.
  simpl.
  entailer!.
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof.
  pre_process.
  subst digit_pre.
  Exists (@nil Z).
  unfold roman_digit, roman_digit_list.
  simpl.
  rewrite app_nil_r.
  entailer!.
  rewrite Zlength_nil.
  lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof.
  pre_process.
  unfold roman_thousand_list.
  rewrite <- Z.eqb_neq in H.
  rewrite H.
  simpl.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval 64).
  rewrite CharArray.full_empty.
  cancel (CharArray.undef_seg retval 0 64).
  unfold problem_156_pre in *.
  simpl.
  lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof.
  pre_process.
  unfold roman_thousand_list.
  rewrite <- Z.eqb_eq in H.
  rewrite H.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_4 : p156_int_to_mini_romank_entail_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_5 : p156_int_to_mini_romank_entail_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_6 : p156_int_to_mini_romank_entail_wit_6.
Proof.
  pre_process.
  Exists ((number_pre / 10) mod 10), ((number_pre / 100) mod 10).
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof.
  pre_process.
  Exists (roman_output_list number_pre), k_2.
  unfold problem_156_spec.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof.
  pre_process.
Qed.
