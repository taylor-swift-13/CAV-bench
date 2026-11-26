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
From SimpleC.EE.CAV.verify_20260706_1102582450_p125_split_words Require Import p125_split_words_goal.
From SimpleC.EE.CAV.verify_20260706_1102582450_p125_split_words Require Import p125_split_words_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.CAV.verify_20260706_1102582450_p125_split_words.coins_125.
Local Open Scope sac.

Lemma proof_of_write_decimal_safety_wit_4 : write_decimal_safety_wit_4.
Proof.
  right.
  pre_process.
  assert (0 <= Z.rem tmp 10 < 10) by (apply Z.rem_bound_pos; lia).
  entailer!; lia.
Qed. 

Lemma proof_of_write_decimal_entail_wit_1 : write_decimal_entail_wit_1.
Proof.
  right.
  pre_process.
  unfold decimal_write_state_125.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg buf_pre digits_pre (digits_pre + 1)).
  - entailer!; lia.
  - sep_apply_l_atomic (CharArray.undef_seg_to_undef_full buf_pre 0 digits_pre).
    replace (buf_pre + 0 * sizeof(CHAR)) with buf_pre by lia.
    replace (digits_pre - 0) with (digits_pre - 1 + 1) by lia.
    change (Zlength (@nil Z)) with 0.
    entailer!; lia.
Qed. 

Lemma proof_of_write_decimal_entail_wit_2 : write_decimal_entail_wit_2.
Proof.
  left.
  pre_process.
  Exists (signed_last_nbits (48 + Z.rem tmp 10) 8 :: done_2).
  unfold decimal_write_state_125.
  unfold decimal_write_state_125 in PreH9.
  replace (CharArray.undef_missing_i buf_pre pos 0 (pos + 1))
    with (CharArray.undef_missing_i buf_pre (pos + 1 - 1) 0 (pos + 1))
    by (replace (pos + 1 - 1) with pos by lia; reflexivity).
  sep_apply (CharArray.undef_missing_i_to_undef_seg_tail buf_pre 0 (pos + 1)); try lia.
  sep_apply_l_atomic (helper_chararray_point_to_full_single
      (buf_pre + pos * sizeof(CHAR)) (signed_last_nbits (48 + Z.rem tmp 10) 8)).
  rewrite Zlength_cons.
  entailer!; try lia.
  - replace (pos + 1 - 1) with pos by lia.
    replace (pos - 1 + 1) with pos by lia.
    replace (buf_pre + (pos - 1 + 1) * sizeof(CHAR))
      with (buf_pre + pos * sizeof(CHAR)) by lia.
    replace (digits_pre - (pos - 1) - 1) with (digits_pre - pos) by lia.
    change (signed_last_nbits (48 + tmp % 10) 8 :: done_2)
      with ((signed_last_nbits (48 + tmp % 10) 8 :: nil) ++ done_2).
    sep_apply_r_atomic (CharArray.full_merge_to_full
      (buf_pre + pos * sizeof(CHAR)) 1 (digits_pre - pos)
      (signed_last_nbits (48 + Z.rem tmp 10) 8 :: nil) done_2).
    + entailer!; lia.
    + replace (buf_pre + pos * sizeof(CHAR) + 1 * sizeof(CHAR))
        with (buf_pre + (pos + 1) * sizeof(CHAR)) by lia.
      entailer!.
  - eapply Z.le_trans with (m := tmp); [apply Z.quot_le_upper_bound; lia | lia].
  - apply Z.quot_pos; lia.
Qed. 

Lemma proof_of_write_decimal_return_wit_1 : write_decimal_return_wit_1.
Proof.
  right.
  pre_process.
  unfold decimal_write_state_125 in PreH9.
  assert (pos = -1) by lia; subst pos.
  Exists done.
  sep_apply_l_atomic (helper_chararray_point_to_full_single
    (buf_pre + digits_pre * sizeof(CHAR)) 0).
  unfold c_string.
  replace (digits_pre - -1 - 1) with digits_pre by lia.
  replace (-1 + 1) with 0 by lia.
  replace (buf_pre + 0 * sizeof(CHAR)) with buf_pre by lia.
  entailer!; try lia.
  sep_apply_r_atomic (CharArray.full_merge_to_full
    buf_pre digits_pre (digits_pre + 1) done (0 :: nil)).
  - entailer!; lia.
  - replace (buf_pre + digits_pre * sizeof(CHAR))
      with (buf_pre + digits_pre * sizeof(CHAR)) by lia.
    replace (digits_pre + 1 - digits_pre) with 1 by lia.
    entailer!; lia.
Qed. 

Lemma proof_of_split_words_entail_wit_1_1 : split_words_entail_wit_1_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_1_2 : split_words_entail_wit_1_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_2_1 : split_words_entail_wit_2_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_2_2 : split_words_entail_wit_2_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_3_1 : split_words_entail_wit_3_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_3_2 : split_words_entail_wit_3_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_4_1 : split_words_entail_wit_4_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_4_2 : split_words_entail_wit_4_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_5_1 : split_words_entail_wit_5_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_5_2 : split_words_entail_wit_5_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_6_1 : split_words_entail_wit_6_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_6_2 : split_words_entail_wit_6_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_7_1 : split_words_entail_wit_7_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_7_2 : split_words_entail_wit_7_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_7_3 : split_words_entail_wit_7_3.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_7_4 : split_words_entail_wit_7_4.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_9_1 : split_words_entail_wit_9_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_9_2 : split_words_entail_wit_9_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_10_1 : split_words_entail_wit_10_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_10_2 : split_words_entail_wit_10_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_11_1 : split_words_entail_wit_11_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_11_2 : split_words_entail_wit_11_2.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_11_3 : split_words_entail_wit_11_3.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_11_4 : split_words_entail_wit_11_4.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_12 : split_words_entail_wit_12.
Proof.
  left.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_12_split_goal_1 : split_words_entail_wit_12_split_goal_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_13_1 : split_words_entail_wit_13_1.
Proof.
  left.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_13_1_split_goal_1 : split_words_entail_wit_13_1_split_goal_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_13_2 : split_words_entail_wit_13_2.
Proof.
  left.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_13_2_split_goal_1 : split_words_entail_wit_13_2_split_goal_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_13_3 : split_words_entail_wit_13_3.
Proof.
  left.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_13_3_split_goal_1 : split_words_entail_wit_13_3_split_goal_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_13_4 : split_words_entail_wit_13_4.
Proof.
  left.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed.

Lemma proof_of_split_words_entail_wit_13_4_split_goal_1 : split_words_entail_wit_13_4_split_goal_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_entail_wit_14 : split_words_entail_wit_14.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_return_wit_1 : split_words_return_wit_1.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_return_wit_3 : split_words_return_wit_3.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 

Lemma proof_of_split_words_return_wit_4 : split_words_return_wit_4.
Proof.
  pre_process; unfold problem_125_pre_z in *; entailer!.
Qed. 
