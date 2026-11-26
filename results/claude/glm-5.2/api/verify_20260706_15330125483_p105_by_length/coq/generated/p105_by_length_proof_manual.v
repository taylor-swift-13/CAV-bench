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
From SimpleC.EE.CAV.verify_20260706_15330125483_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.verify_20260706_15330125483_p105_by_length Require Import p105_by_length_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p105_by_length.
Local Open Scope sac.

Lemma proof_of_by_length_entail_wit_1_split_goal_1 : by_length_entail_wit_1_split_goal_1.
Proof.
  unfold by_length_entail_wit_1_split_goal_1. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_2 : by_length_entail_wit_1_split_goal_2.
Proof.
  unfold by_length_entail_wit_1_split_goal_2. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_3 : by_length_entail_wit_1_split_goal_3.
Proof.
  unfold by_length_entail_wit_1_split_goal_3. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_4 : by_length_entail_wit_1_split_goal_4.
Proof.
  unfold by_length_entail_wit_1_split_goal_4. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_5 : by_length_entail_wit_1_split_goal_5.
Proof.
  unfold by_length_entail_wit_1_split_goal_5. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_6 : by_length_entail_wit_1_split_goal_6.
Proof.
  unfold by_length_entail_wit_1_split_goal_6. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_7 : by_length_entail_wit_1_split_goal_7.
Proof.
  unfold by_length_entail_wit_1_split_goal_7. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_8 : by_length_entail_wit_1_split_goal_8.
Proof.
  unfold by_length_entail_wit_1_split_goal_8. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_9 : by_length_entail_wit_1_split_goal_9.
Proof.
  unfold by_length_entail_wit_1_split_goal_9. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_10 : by_length_entail_wit_1_split_goal_10.
Proof.
  unfold by_length_entail_wit_1_split_goal_10. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_spatial : by_length_entail_wit_1_split_goal_spatial.
Proof.
  Admitted.

Lemma proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Proof.
  left. pre_process.
  unfold digit_literals_heap_105, all_digit_literals_105 in *. simpl.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  cancel (IntArray.full arr_pre arr_size_pre input_l).
  cancel (GlobalStrings_missing LitMap [one_literal_105]).
  sep_apply (nine_lit_to_store_105 LitMap).
  sep_apply (eight_lit_to_store_105 LitMap).
  sep_apply (seven_lit_to_store_105 LitMap).
  sep_apply (six_lit_to_store_105 LitMap).
  sep_apply (five_lit_to_store_105 LitMap).
  sep_apply (four_lit_to_store_105 LitMap).
  sep_apply (three_lit_to_store_105 LitMap).
  sep_apply (two_lit_to_store_105 LitMap).
  sep_apply (one_lit_to_store_105 LitMap).
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_1 : by_length_entail_wit_2_split_goal_1.
Proof.
  unfold by_length_entail_wit_2_split_goal_1. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_2 : by_length_entail_wit_2_split_goal_2.
Proof.
  unfold by_length_entail_wit_2_split_goal_2. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_spatial : by_length_entail_wit_2_split_goal_spatial.
Proof.
  unfold by_length_entail_wit_2_split_goal_spatial. intros. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof.
  Admitted.

Lemma proof_of_by_length_entail_wit_3_split_goal_1 : by_length_entail_wit_3_split_goal_1.
Proof.
  unfold by_length_entail_wit_3_split_goal_1. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_3_split_goal_2 : by_length_entail_wit_3_split_goal_2.
Proof.
  unfold by_length_entail_wit_3_split_goal_2. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_3_split_goal_spatial : by_length_entail_wit_3_split_goal_spatial.
Proof.
  unfold by_length_entail_wit_3_split_goal_spatial. intros. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof.
  Admitted.

Lemma proof_of_by_length_entail_wit_4_split_goal_spatial : by_length_entail_wit_4_split_goal_spatial.
Proof.
  unfold by_length_entail_wit_4_split_goal_spatial. intros.
  assert (Hi : i = arr_size_pre) by lia.
  assert (Htl : tmp_l = input_l). { rewrite PreH24. unfold copy_prefix_105. rewrite Hi, PreH18.
    pose proof (Zlength_nonneg input_l). rewrite PreH16. lia. }
  subst. rewrite PreH16. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof.
  Admitted.

Lemma proof_of_by_length_entail_wit_5_split_goal_1 : by_length_entail_wit_5_split_goal_1.
Proof.
  unfold by_length_entail_wit_5_split_goal_1. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_5_split_goal_2 : by_length_entail_wit_5_split_goal_2.
Proof.
  unfold by_length_entail_wit_5_split_goal_2. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_5_split_goal_3 : by_length_entail_wit_5_split_goal_3.
Proof.
  unfold by_length_entail_wit_5_split_goal_3. intros.
  unfold derivable1, coq_prop. intros.
  try solve [apply digit_payloads_string_safe_105_proof]; try solve [unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia]; try solve [unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity]; try solve [simpl; reflexivity]; try solve [apply copy_prefix_105_Zlength; lia]; try solve [subst; apply copy_prefix_105_snoc; lia]; try solve [apply int_range_list_105_perm with sorted_l_2; assumption]; try solve [eapply Permutation_trans; eassumption]; try solve [unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption]; try solve [reflexivity]; try solve [assumption]; try solve [lia].
Qed.

Lemma proof_of_by_length_entail_wit_5_split_goal_spatial : by_length_entail_wit_5_split_goal_spatial.
Proof.
  unfold by_length_entail_wit_5_split_goal_spatial. intros. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Proof.
  Admitted.

Lemma proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Proof.
  right. pre_process.
  Exists (@nil (list Z)).
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - 0) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; unfold output_state_105; repeat split; try lia; unfold digit_words_between_105, digit_ptrs_between_105; replace (arr_size_pre - 0) with arr_size_pre by lia; rewrite PreH18; rewrite sublist_self by (pose proof (Zlength_nonneg sorted_l_2); lia); simpl; try reflexivity].
  all: try solve [dump_pre_spatial; simpl; lia].
  unfold digit_ptrs_between_105. replace (arr_size_pre - 0) with arr_size_pre by lia.
  rewrite PreH18. rewrite sublist_self by (pose proof (Zlength_nonneg sorted_l_2); lia). simpl. entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_7 : by_length_entail_wit_7.
Proof.
  right. pre_process.
  Exists output_rows_2.
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_8 : by_length_entail_wit_8.
Proof.
  right. pre_process.
  Exists output_rows_2. Exists sorted_l.
  Exists (digit_ptrs_between_105 LitMap sorted_l (arr_size_pre - k) arr_size_pre).
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_1 : by_length_entail_wit_9_1.
Proof.
  right. pre_process.
  Exists output_rows_2.
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_skip_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_false_iff; right; apply Z.leb_gt; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_2 : by_length_entail_wit_9_2.
Proof.
  right. pre_process.
  Exists output_rows_2.
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_skip_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_false_iff; left; apply Z.leb_gt; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_3 : by_length_entail_wit_9_3.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 1]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 1]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_4 : by_length_entail_wit_9_4.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 2]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 2]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_5 : by_length_entail_wit_9_5.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 3]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 3]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_6 : by_length_entail_wit_9_6.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 4]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 4]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_7 : by_length_entail_wit_9_7.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 5]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 5]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_8 : by_length_entail_wit_9_8.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 6]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 6]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_9 : by_length_entail_wit_9_9.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 7]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 7]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_10 : by_length_entail_wit_9_10.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 8]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 8]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_9_11 : by_length_entail_wit_9_11.
Proof.
  right. pre_process.
  Exists (output_rows_2 ++ [digit_payload_105 9]).
  Exists (output_ptrs_2 ++ [digit_ptr_105 LitMap 9]).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply (output_state_105_hit_step LitMap sorted_l_2 k d); [lia | reflexivity |]; unfold target_digit_105; apply andb_true_iff; split; apply Z.leb_le; lia].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_10 : by_length_entail_wit_10.
Proof.
  right. pre_process.
  Exists output_rows_2.
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - (k + 1)) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_11 : by_length_entail_wit_11.
Proof.
  right. pre_process.
  Exists output_rows_2.
  Exists (digit_ptrs_between_105 LitMap sorted_l_2 (arr_size_pre - k) arr_size_pre).
  Exists sorted_l_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply problem_105_spec_z_of_output_state_intro; assumption].
  entailer!.
Qed.

Lemma proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Proof.
  right. pre_process.
  Exists (digit_ptrs_between_105 LitMap sorted_l (arr_size_pre - arr_size_pre) arr_size_pre).
  Exists output_rows_2. Exists out_size. Exists data_2.
  repeat (split_pure_spatial || split_pures).
all: try solve [dump_pre_spatial; apply digit_payloads_string_safe_105_proof].
  all: try solve [dump_pre_spatial; unfold digit_ptr_105, digit_literal_105, one_literal_105, two_literal_105, three_literal_105, four_literal_105, five_literal_105, six_literal_105, seven_literal_105, eight_literal_105, nine_literal_105 in *; simpl; lia].
  all: try solve [dump_pre_spatial; unfold copy_prefix_105; rewrite Zsublist_nil by lia; reflexivity].
  all: try solve [dump_pre_spatial; simpl; reflexivity].
  all: try solve [dump_pre_spatial; apply copy_prefix_105_Zlength; lia].
  all: try solve [dump_pre_spatial; subst; apply copy_prefix_105_snoc; lia].
  all: try solve [dump_pre_spatial; apply int_range_list_105_perm with sorted_l_2; assumption].
  all: try solve [dump_pre_spatial; eapply Permutation_trans; eassumption].
  all: try solve [dump_pre_spatial; unfold sorted_int_list_by in *; match goal with H : sublist _ _ ?l = _ |- context [?l] => rewrite <- H end; assumption].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; reflexivity].
  all: try solve [dump_pre_spatial; apply problem_105_spec_z_of_output_state_intro; assumption].
  unfold digit_ptrs_between_105. replace (arr_size_pre - arr_size_pre) with 0 by lia.
  rewrite PreH16. rewrite sublist_self by (pose proof (Zlength_nonneg sorted_l); lia). simpl. entailer!.
Qed.

