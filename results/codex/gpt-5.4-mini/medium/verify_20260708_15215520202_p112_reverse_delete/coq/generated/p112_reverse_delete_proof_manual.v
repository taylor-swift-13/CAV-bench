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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260708_15215520202_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260708_15215520202_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p112_reverse_delete.
Local Open Scope sac.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_1 : reverse_delete_safety_wit_20_split_goal_1.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 - i <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_2 : reverse_delete_safety_wit_20_split_goal_2.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof.
  left.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 - i <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_1 : reverse_delete_safety_wit_21_split_goal_1.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_2 : reverse_delete_safety_wit_21_split_goal_2.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_1 : reverse_delete_safety_wit_22_split_goal_1.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_2 : reverse_delete_safety_wit_22_split_goal_2.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_1 : reverse_delete_safety_wit_23_split_goal_1.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_2 : reverse_delete_safety_wit_23_split_goal_2.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_1 : reverse_delete_safety_wit_28_split_goal_1.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_2 : reverse_delete_safety_wit_28_split_goal_2.
Proof.
  pre_process_default.
  pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_1 : reverse_delete_safety_wit_29_split_goal_1.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
  assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_2 : reverse_delete_safety_wit_29_split_goal_2.
Proof.
  pre_process_default.
    pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH21) as Hlen.
  pose proof (Zlength_nonneg filtered_l) as Hk0.
  rewrite <- PreH5 in Hk0.
  rewrite PreH4 in Hlen.
  assert (Hdiv : k ÷ 2 <= k).
  { apply Z.quot_le_upper_bound; lia. }
  entailer!.
Qed.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof.
  pre_process.
  apply _derivable1_andp_intros; [entailer!; try lia |].
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Htmp : k - 1 <= string_length s_l + 1) by lia.
    assert (Hmax : string_length s_l + 1 <= 2147483647) by lia.
    entailer!.
  - pose proof (filter_prefix_state_112_length_le s_l c_l n filtered_l PreH20) as Hlen.
    pose proof (Zlength_nonneg filtered_l) as Hk0.
    rewrite <- PreH5 in Hk0.
    rewrite PreH4 in Hlen.
    assert (Hdiv : k ÷ 2 <= k).
    { apply Z.quot_le_upper_bound; lia. }
    entailer!.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_1 : reverse_delete_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  eapply filter_prefix_state_112_initial; eauto.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_2 : reverse_delete_entail_wit_1_split_goal_2.
Proof.
  pre_process_default.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_3 : reverse_delete_entail_wit_1_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_spatial : reverse_delete_entail_wit_1_split_goal_spatial.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  pre_process.
  Exists nil (reverse_delete_rows_112 s_l c_l) retval_4.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. eapply filter_prefix_state_112_initial; eauto.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial.
      rewrite rows_to_output_reverse_delete_rows_112.
      rewrite problem_112_spec_z_reverse_delete_rows_112; eauto.
    + dump_pre_spatial.
      rewrite Zlength_reverse_delete_rows_112.
      reflexivity.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_1 : reverse_delete_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_2 : reverse_delete_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_3 : reverse_delete_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_4 : reverse_delete_entail_wit_2_split_goal_4.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_spatial : reverse_delete_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof.
  pre_process.
  Exists (app filtered_l_2 (Znth i (c_string (s_l)) 0 :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial. exact PreH21.
    + dump_pre_spatial. exact PreH22.
    + dump_pre_spatial. exact PreH23.
    + dump_pre_spatial. exact PreH24.
    + dump_pre_spatial.
      pose proof (strchr_result_zero_not_in_112 c_l (Znth i (c_string (s_l)) 0) retval c_pre) as Hnot.
      assert (Znth i (c_string (s_l)) 0 <> 0) by (destruct (Znth i (c_string (s_l)) 0); simpl in *; lia).
      specialize (Hnot PreH2 H0).
      unfold char_in_z_112 in Hnot.
      rewrite <- not_true_iff_false in Hnot.
      rewrite <- char_in_zb_112_false_iff in Hnot.
      (* Fall back to the generated step lemma after proving non-membership. *)
      pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH20) as Hrange.
      assert (0 <= i < string_length s_l) by (rewrite PreH8; lia).
      pose proof (filter_prefix_state_112_step_add s_l c_l i filtered_l_2 Hrange Hnot) as Hstep.
      exact Hstep.
    + dump_pre_spatial. rewrite Zlength_app. simpl. lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_1 : reverse_delete_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_2 : reverse_delete_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_3 : reverse_delete_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_spatial : reverse_delete_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3 : reverse_delete_entail_wit_3.
Proof.
  pre_process.
  Exists (filtered_l_2 ++ [Znth i (c_string (s_l)) 0]).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial. exact PreH21.
    + dump_pre_spatial. exact PreH22.
    + dump_pre_spatial. exact PreH23.
    + dump_pre_spatial. exact PreH24.
    + dump_pre_spatial.
      assert (0 <= i < string_length s_l) by (rewrite PreH8; lia).
      pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH20 H) as Hrange.
      exact Hrange.
Qed.

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof.
  pre_process.
  Exists (reverse_delete_rows_112 s_l c_l).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial. exact PreH21.
    + dump_pre_spatial.
      rewrite rows_to_output_reverse_delete_rows_112.
      rewrite problem_112_spec_z_reverse_delete_rows_112; eauto.
Qed.

Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof.
  pre_process.
  Exists (reverse_delete_rows_112 s_l c_l).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial. exact PreH21.
    + dump_pre_spatial.
      rewrite rows_to_output_reverse_delete_rows_112.
      rewrite problem_112_spec_z_reverse_delete_rows_112; eauto.
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_3 : reverse_delete_entail_wit_8_3.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_4 : reverse_delete_entail_wit_8_4.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_13_1 : reverse_delete_entail_wit_13_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_entail_wit_13_2 : reverse_delete_entail_wit_13_2.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_1 : reverse_delete_return_wit_1_split_goal_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_spatial : reverse_delete_return_wit_1_split_goal_spatial.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof.
  pre_process.
  Exists (cons filtered (cons truth nil)) (reverse_delete_rows_112 s_l c_l) data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial.
      rewrite rows_to_output_reverse_delete_rows_112.
      rewrite problem_112_spec_z_reverse_delete_rows_112; eauto.
    + dump_pre_spatial.
      rewrite Zlength_reverse_delete_rows_112.
      reflexivity.
Qed.

Lemma proof_of_reverse_delete_return_wit_2_split_goal_1 : reverse_delete_return_wit_2_split_goal_1.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_return_wit_2_split_goal_spatial : reverse_delete_return_wit_2_split_goal_spatial.
Proof.
  pre_process.
  cancel.
Qed.

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof.
  pre_process.
  Exists (cons filtered (cons truth nil)) (reverse_delete_rows_112 s_l c_l) data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
    + dump_pre_spatial. exact PreH20.
    + dump_pre_spatial.
      rewrite rows_to_output_reverse_delete_rows_112.
      rewrite problem_112_spec_z_reverse_delete_rows_112; eauto.
    + dump_pre_spatial.
      rewrite Zlength_reverse_delete_rows_112.
      reflexivity.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure_split_goal_1 : reverse_delete_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof.
  pre_process.
  left.
  split.
  - rewrite PreH1. rewrite PreH4 in PreH1. lia.
  - rewrite PreH1. rewrite PreH4 in PreH1. lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_1 : reverse_delete_partial_solve_wit_5_pure_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH30) as Hrange.
  assert (0 <= i < string_length s_l) by (rewrite PreH18; lia).
  exact Hrange.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_2 : reverse_delete_partial_solve_wit_5_pure_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof.
  pre_process.
  left.
  split.
  - exact PreH29.
  - split.
    + exact PreH32.
    + pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH30) as Hrange.
      assert (0 <= i < string_length s_l) by (rewrite PreH18; lia).
      exact Hrange.
Qed.
