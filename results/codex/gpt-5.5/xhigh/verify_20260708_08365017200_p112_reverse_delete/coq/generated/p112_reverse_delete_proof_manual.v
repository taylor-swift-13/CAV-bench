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
From SimpleC.EE.CAV.verify_20260708_08365017200_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260708_08365017200_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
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
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_2 : reverse_delete_safety_wit_20_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH20).
  pose proof (Zlength_nonneg filtered_l).
  assert (k ÷ 2 <= k) by (rewrite PreH5; apply Z.quot_le_upper_bound; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_1 : reverse_delete_safety_wit_21_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_2 : reverse_delete_safety_wit_21_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH20).
  pose proof (Zlength_nonneg filtered_l).
  assert (k ÷ 2 <= k) by (rewrite PreH5; apply Z.quot_le_upper_bound; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_1 : reverse_delete_safety_wit_22_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_2 : reverse_delete_safety_wit_22_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH20).
  pose proof (Zlength_nonneg filtered_l).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_1 : reverse_delete_safety_wit_23_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_2 : reverse_delete_safety_wit_23_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH20).
  pose proof (Zlength_nonneg filtered_l).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_1 : reverse_delete_safety_wit_28_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_2 : reverse_delete_safety_wit_28_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH21).
  pose proof (Zlength_nonneg filtered_l).
  assert (k ÷ 2 <= k) by (rewrite PreH6; apply Z.quot_le_upper_bound; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_1 : reverse_delete_safety_wit_29_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_2 : reverse_delete_safety_wit_29_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof.
  pre_process.
  pose proof (filter_prefix_state_112_length_le _ _ _ _ PreH21).
  pose proof (Zlength_nonneg filtered_l).
  assert (k ÷ 2 <= k) by (rewrite PreH6; apply Z.quot_le_upper_bound; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_1 : reverse_delete_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_2 : reverse_delete_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_3 : reverse_delete_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_spatial : reverse_delete_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  unfold reverse_delete_entail_wit_1; right.
  pre_process.
  split_pure_spatial.
  - cancel (PtrArray.undef_full retval_4 2).
    cancel (CharArray.undef_full retval_2 (retval + 1)).
  - split_pures.
    + dump_pre_spatial. apply filter_prefix_state_112_initial.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. rewrite PreH4. unfold string_length. apply Zlength_nonneg.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_1 : reverse_delete_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_2 : reverse_delete_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_3 : reverse_delete_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_4 : reverse_delete_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_spatial : reverse_delete_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof.
  unfold reverse_delete_entail_wit_2; right.
  pre_process.
  subst retval.
  assert (Hi : 0 <= i < string_length s_l) by lia.
  pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH20 Hi)
    as [Hrange Hnz].
  assert (Hinside : Znth i (c_string s_l) 0 = Znth i s_l 0)
    by (apply c_string_Znth_inside_112; exact Hi).
  assert (Hsigned :
    signed_last_nbits (Znth i (c_string s_l) 0) 8 = Znth i (c_string s_l) 0).
  {
    apply signed_last_nbits_eq; [lia |].
    change (2 ^ (8 - 1)) with 128.
    change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
    lia. }
  split_pure_spatial.
  - cancel (PtrArray.undef_full data 2).
  - split_pures.
    + dump_pre_spatial.
      rewrite Hsigned, Hinside.
      change (filtered_l_2 +:: Znth i s_l 0) with
        (filtered_l_2 ++ (Znth i s_l 0 :: nil)).
      apply filter_prefix_state_112_step_add; [exact PreH24 | unfold string_length in *; lia |].
      rewrite <- Hinside.
      apply (strchr_result_zero_not_in_112 c_l (Znth i (c_string s_l) 0) c_pre);
        [exact PreH2 |].
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      exact Hnz.
    + dump_pre_spatial.
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      lia.
    + dump_pre_spatial.
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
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
  unfold reverse_delete_entail_wit_3; right.
  pre_process.
  assert (Hi : 0 <= i < string_length s_l) by lia.
  pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH20 Hi)
    as [Hrange Hnz].
  assert (Hinside : Znth i (c_string s_l) 0 = Znth i s_l 0)
    by (apply c_string_Znth_inside_112; exact Hi).
  split_pure_spatial.
  - cancel (PtrArray.undef_full data 2).
  - split_pures.
    + dump_pre_spatial.
      apply filter_prefix_state_112_step_skip; [exact PreH24 | unfold string_length in *; lia |].
      rewrite <- Hinside.
      apply (strchr_result_nonzero_in_112 c_l (Znth i (c_string s_l) 0) retval c_pre);
        [exact PreH2 | exact PreH1 |].
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      exact Hnz.
    + dump_pre_spatial.
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      lia.
    + dump_pre_spatial.
      change (Znth i (c_string s_l) 0) with (Znth i (naive_C_Rules.c_string s_l) 0).
      lia.
Qed.

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof.
  unfold reverse_delete_entail_wit_5; right.
  pre_process.
  assert (i = n) by lia.
  subst i.
  Exists filtered_l_2.
  split_pure_spatial.
  - unfold store_string, c_string, string_length.
    rewrite <- PreH10.
    cancel (CharArray.full filtered (k + 1) (filtered_l_2 ++ 0 :: nil)).
    cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof.
  pre_process.
  Left.
  Exists filtered_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite PreH2. apply Z.quot_pos; [apply Zlength_nonneg | lia].
    + subst pal. apply palindrome_scan_state_112_initial.
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof.
  pre_process.
  Left.
  Exists filtered_l_2.
  assert (Hk_nonneg : 0 <= k) by (rewrite PreH6; apply Zlength_nonneg).
  assert (Hq_le_k : k ÷ 2 <= k)
    by (apply Z.quot_le_upper_bound; lia).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst pal.
    assert (Hi1 : 0 <= i < string_length filtered_l_2) by (unfold string_length; lia).
    assert (Hi2 : 0 <= k - 1 - i < string_length filtered_l_2) by (unfold string_length; lia).
    change (Znth i (c_string filtered_l_2) 0) with
      (Znth i (naive_C_Rules.c_string filtered_l_2) 0) in PreH1.
    change (Znth (k - 1 - i) (c_string filtered_l_2) 0) with
      (Znth (k - 1 - i) (naive_C_Rules.c_string filtered_l_2) 0) in PreH1.
    rewrite (c_string_Znth_inside_112 filtered_l_2 i Hi1) in PreH1.
    rewrite (c_string_Znth_inside_112 filtered_l_2 (k - 1 - i) Hi2) in PreH1.
    rewrite PreH6 in PreH1.
    apply palindrome_scan_state_112_step_match; [exact PreH22 | lia | exact PreH1].
Qed.

Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof.
  pre_process.
  Right.
  Exists filtered_l_2.
  assert (Hk_nonneg : 0 <= k) by (rewrite PreH6; apply Zlength_nonneg).
  assert (Hq_le_k : k ÷ 2 <= k)
    by (apply Z.quot_le_upper_bound; lia).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (store_string filtered filtered_l_2).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (PtrArray.undef_full data 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst pal.
    apply palindrome_scan_state_112_step_false; [exact PreH22 | lia].
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof.
  pre_process.
  Left.
  Exists filtered_l_2.
  assert (Hk_nonneg : 0 <= k) by (rewrite PreH9; apply Zlength_nonneg).
  assert (Hq_le_k : k ÷ 2 <= k)
    by (apply Z.quot_le_upper_bound; lia).
  split_pure_spatial.
  - sep_apply_l_atomic (PtrArray.seg_single data 0 filtered).
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data 0 2).
    + dump_pre_spatial. lia.
    + unfold store_string, c_string, string_length.
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
      cancel (store_string s_pre s_l).
      cancel (store_string c_pre c_l).
      cancel (store_string filtered filtered_l_2).
      cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
      change (0 + 1) with 1.
      cancel (PtrArray.seg data 0 1 (filtered :: nil)).
      cancel (PtrArray.undef_seg data 1 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst pal.
    eapply palindrome_scan_state_112_false_extend; [exact PreH25 | lia].
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof.
  pre_process.
  Left.
  Exists filtered_l_2.
  assert (Hk_nonneg : 0 <= k) by (rewrite PreH9; apply Zlength_nonneg).
  assert (Hq_le_k : k ÷ 2 <= k)
    by (apply Z.quot_le_upper_bound; lia).
  split_pure_spatial.
  - sep_apply_l_atomic (PtrArray.seg_single data 0 filtered).
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data 0 2).
    + dump_pre_spatial. lia.
    + unfold store_string, c_string, string_length.
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
      cancel (store_string s_pre s_l).
      cancel (store_string c_pre c_l).
      cancel (store_string filtered filtered_l_2).
      cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
      change (0 + 1) with 1.
      cancel (PtrArray.seg data 0 1 (filtered :: nil)).
      cancel (PtrArray.undef_seg data 1 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst pal.
    assert (Hi1 : 0 <= i < string_length filtered_l_2) by (unfold string_length; lia).
    assert (Hi2 : 0 <= k - 1 - i < string_length filtered_l_2) by (unfold string_length; lia).
    change (Znth i (c_string filtered_l_2) 0) with
      (Znth i (naive_C_Rules.c_string filtered_l_2) 0) in PreH4.
    change (Znth (k - 1 - i) (c_string filtered_l_2) 0) with
      (Znth (k - 1 - i) (naive_C_Rules.c_string filtered_l_2) 0) in PreH4.
    rewrite (c_string_Znth_inside_112 filtered_l_2 i Hi1) in PreH4.
    rewrite (c_string_Znth_inside_112 filtered_l_2 (k - 1 - i) Hi2) in PreH4.
    rewrite PreH9 in PreH4.
    pose proof (palindrome_scan_state_112_step_mismatch filtered_l_2 i PreH25 ltac:(lia) PreH4) as Hstep.
    eapply palindrome_scan_state_112_false_extend; [exact Hstep | lia].
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_3 : reverse_delete_entail_wit_8_3.
Proof.
  pre_process.
  Left.
  Exists filtered_l_2.
  assert (i = k ÷ 2) by lia.
  subst i.
  split_pure_spatial.
  - sep_apply_l_atomic (PtrArray.seg_single data 0 filtered).
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data 0 2).
    + dump_pre_spatial. lia.
    + unfold store_string, c_string, string_length.
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
      cancel (store_string s_pre s_l).
      cancel (store_string c_pre c_l).
      cancel (store_string filtered filtered_l_2).
      cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
      change (0 + 1) with 1.
      cancel (PtrArray.seg data 0 1 (filtered :: nil)).
      cancel (PtrArray.undef_seg data 1 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_reverse_delete_entail_wit_8_4 : reverse_delete_entail_wit_8_4.
Proof.
  pre_process.
  Right.
  Exists filtered_l_2.
  assert (i = k ÷ 2) by lia.
  subst i.
  split_pure_spatial.
  - sep_apply_l_atomic (PtrArray.seg_single data 0 filtered).
    sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data 0 2).
    + dump_pre_spatial. lia.
    + unfold store_string, c_string, string_length.
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
      cancel (store_string s_pre s_l).
      cancel (store_string c_pre c_l).
      cancel (store_string filtered filtered_l_2).
      cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
      change (0 + 1) with 1.
      cancel (PtrArray.seg data 0 1 (filtered :: nil)).
      cancel (PtrArray.undef_seg data 1 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_reverse_delete_entail_wit_13_1 : reverse_delete_entail_wit_13_1.
Proof.
  pre_process.
  Left.
  Exists (reverse_delete_rows_112 s_l c_l) (filtered :: truth :: nil) filtered_l_2.
  assert (Hn : n = Zlength s_l) by (rewrite PreH5; unfold string_length; reflexivity).
  rewrite Hn in PreH20.
  pose proof (filter_prefix_state_112_full s_l c_l filtered_l_2 PreH20) as Hfull.
  subst pal.
  rewrite PreH6 in PreH21.
  pose proof (palindrome_scan_state_112_false_full filtered_l_2 PreH21) as Hpal.
  split_pure_spatial.
  - unfold reverse_delete_rows_112.
    rewrite <- Hfull.
    rewrite Hpal.
    unfold store_string, string_length.
    change (1 + 1) with 2.
    change ((filtered :: nil) +:: truth) with (filtered :: truth :: nil).
    change (Znth 0 (filtered :: truth :: nil) 0) with filtered.
    change (Znth 1 (filtered :: truth :: nil) 0) with truth.
    change (Znth 0 (naive_C_Rules.c_string filtered_l_2
              :: bool_row_112 false :: nil) nil)
      with (naive_C_Rules.c_string filtered_l_2).
    change (Znth 1 (naive_C_Rules.c_string filtered_l_2
              :: bool_row_112 false :: nil) nil)
      with (bool_row_112 false).
    rewrite !c_string_Zlength_112.
    change (Zlength (bool_row_112 false)) with 6.
    unfold naive_C_Rules.string_length.
    change (naive_C_Rules.c_string filtered_l_2) with (c_string filtered_l_2).
    rewrite <- PreH6.
    rewrite <- Hn.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (CharArray.full s_pre (n + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (Zlength c_l + 1) (c_string c_l)).
    cancel (PtrArray.seg data 0 2 (filtered :: truth :: nil)).
    cancel (CharArray.full filtered (k + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (CharArray.full truth 6 (bool_row_112 false)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
      try apply Zlength_reverse_delete_rows_112;
      try (apply problem_112_spec_z_reverse_delete_rows_112; exact PreH16);
      try (rewrite Hn; exact PreH20);
      try (rewrite PreH6; exact PreH21).
Qed.

Lemma proof_of_reverse_delete_entail_wit_13_2 : reverse_delete_entail_wit_13_2.
Proof.
  pre_process.
  Right.
  Exists (reverse_delete_rows_112 s_l c_l) (filtered :: truth :: nil) filtered_l_2.
  assert (Hn : n = Zlength s_l) by (rewrite PreH5; unfold string_length; reflexivity).
  rewrite Hn in PreH20.
  pose proof (filter_prefix_state_112_full s_l c_l filtered_l_2 PreH20) as Hfull.
  subst pal.
  rewrite PreH6 in PreH21.
  pose proof (palindrome_scan_state_112_true_full filtered_l_2 PreH21) as Hpal.
  split_pure_spatial.
  - unfold reverse_delete_rows_112.
    rewrite <- Hfull.
    rewrite Hpal.
    unfold store_string, string_length.
    change (1 + 1) with 2.
    change ((filtered :: nil) +:: truth) with (filtered :: truth :: nil).
    change (Znth 0 (filtered :: truth :: nil) 0) with filtered.
    change (Znth 1 (filtered :: truth :: nil) 0) with truth.
    change (Znth 0 (naive_C_Rules.c_string filtered_l_2
              :: bool_row_112 true :: nil) nil)
      with (naive_C_Rules.c_string filtered_l_2).
    change (Znth 1 (naive_C_Rules.c_string filtered_l_2
              :: bool_row_112 true :: nil) nil)
      with (bool_row_112 true).
    rewrite !c_string_Zlength_112.
    change (Zlength (bool_row_112 true)) with 5.
    unfold naive_C_Rules.string_length.
    change (naive_C_Rules.c_string filtered_l_2) with (c_string filtered_l_2).
    rewrite <- PreH6.
    rewrite <- Hn.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (CharArray.full s_pre (n + 1) (c_string s_l)).
    cancel (CharArray.full c_pre (Zlength c_l + 1) (c_string c_l)).
    cancel (PtrArray.seg data 0 2 (filtered :: truth :: nil)).
    cancel (CharArray.full filtered (k + 1) (c_string filtered_l_2)).
    cancel (CharArray.undef_seg filtered (k + 1) (n + 1)).
    cancel (CharArray.full truth 5 (bool_row_112 true)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
      try apply Zlength_reverse_delete_rows_112;
      try (apply problem_112_spec_z_reverse_delete_rows_112; exact PreH16);
      try (rewrite Hn; exact PreH20);
      try (rewrite PreH6; exact PreH21).
Qed.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_1 : reverse_delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_spatial : reverse_delete_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof.
  left.
  pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (PtrArray.seg data_2 0 2 output_ptrs_2).
    cancel (CharArray.full (Znth 0 output_ptrs_2 0)
              (Zlength (Znth 0 output_rows_2 nil))
              (Znth 0 output_rows_2 nil)).
    cancel (CharArray.undef_seg (Znth 0 output_ptrs_2 0)
              (Zlength (Znth 0 output_rows_2 nil))
              (string_length s_l + 1)).
    cancel (CharArray.full (Znth 1 output_ptrs_2 0)
              (Zlength (Znth 1 output_rows_2 nil))
              (Znth 1 output_rows_2 nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    rewrite PreH10. rewrite !Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_reverse_delete_return_wit_2_split_goal_1 : reverse_delete_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_2_split_goal_spatial : reverse_delete_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof.
  left.
  pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (store_string s_pre s_l).
    cancel (store_string c_pre c_l).
    cancel (PtrArray.seg data_2 0 2 output_ptrs_2).
    cancel (CharArray.full (Znth 0 output_ptrs_2 0)
              (Zlength (Znth 0 output_rows_2 nil))
              (Znth 0 output_rows_2 nil)).
    cancel (CharArray.undef_seg (Znth 0 output_ptrs_2 0)
              (Zlength (Znth 0 output_rows_2 nil))
              (string_length s_l + 1)).
    cancel (CharArray.full (Znth 1 output_ptrs_2 0)
              (Zlength (Znth 1 output_rows_2 nil))
              (Znth 1 output_rows_2 nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    rewrite PreH10. rewrite !Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure_split_goal_1 : reverse_delete_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof.
  left.
  pre_process.
  pose proof (Zlength_nonneg s_l).
  split_pures; dump_pre_spatial; rewrite PreH1; unfold string_length in *; lia.
Qed.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_1 : reverse_delete_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_2 : reverse_delete_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof.
  left.
  pre_process.
  assert (Hi : 0 <= i < string_length s_l) by lia.
  pose proof (valid_reverse_delete_input_112_s_char_range s_l c_l i PreH16 Hi)
    as Hrange.
  destruct Hrange as [[Hlo Hhi] _].
  split_pures; dump_pre_spatial; try assumption; lia.
Qed.
