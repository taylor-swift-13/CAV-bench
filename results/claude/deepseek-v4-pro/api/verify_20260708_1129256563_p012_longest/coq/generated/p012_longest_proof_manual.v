Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260708_1129256563_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260708_1129256563_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma rows_well_formed_12_Znth :
  forall rows n i,
    rows_well_formed_12 rows n ->
    0 <= i < n ->
    let row := Znth i rows nil in
    let payload := row_payload_z_12 row in
    row = c_string payload /\
    valid_string payload /\
    string_length payload < INT_MAX.
Proof.
  intros rows n i Hwf Hi.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [Hlen Hforall].
  specialize (Hforall i Hi).
  exact Hforall.
Qed.

Lemma longest_prefix_z_12_zero :
  forall rows,
    0 <= Zlength rows ->
    longest_prefix_z_12 rows 0 (-1) (-1).
Proof.
  intros rows Hlen.
  unfold longest_prefix_z_12.
  split.
  - lia.
  - left. auto.
Qed.

Lemma longest_prefix_z_12_step_le :
  forall rows k best_idx best,
    k < Zlength rows ->
    longest_prefix_z_12 rows k best_idx best ->
    row_len_z_12 (Znth k rows nil) <= best ->
    longest_prefix_z_12 rows (k + 1) best_idx best.
Proof.
  intros rows k best_idx best Hk_lt Hprev Hle.
  unfold longest_prefix_z_12 in *.
  destruct Hprev as [Hkrange Hcases].
  split.
  - destruct Hkrange as [Hk_low _].
    split; [lia|].
    lia.
  - destruct Hcases as [Hzero | Hpos].
    + destruct Hzero as [Hk0 [Hbi Hbl]].
      subst k best_idx best.
      assert (0 <= row_len_z_12 (Znth 0 rows nil)).
      { unfold row_len_z_12. apply string_length_nonneg. }
      lia.
    + destruct Hpos as [Hkpos [Hbi_range [Hbest_eq [Hall_le Hall_lt]]]].
      right.
      split; [lia|].
      split; [|split; [|split]].
      * split; [apply Hbi_range | lia].
      * exact Hbest_eq.
      * intros j Hj.
        assert (Hj' : 0 <= j < k \/ j = k) by lia.
        destruct Hj' as [Hj_lt | Hj_eq].
        -- apply Hall_le in Hj_lt. lia.
        -- subst j. exact Hle.
      * intros j Hj.
        apply Hall_lt in Hj.
        exact Hj.
Qed.

Lemma longest_prefix_z_12_step_gt :
  forall rows k best_idx best,
    k < Zlength rows ->
    longest_prefix_z_12 rows k best_idx best ->
    row_len_z_12 (Znth k rows nil) > best ->
    longest_prefix_z_12 rows (k + 1) k (row_len_z_12 (Znth k rows nil)).
Proof.
  intros rows k best_idx best Hk_lt Hprev Hgt.
  unfold longest_prefix_z_12 in *.
  destruct Hprev as [Hkrange Hcases].
  split.
  - destruct Hkrange as [Hk_low _].
    split; [lia|].
    lia.
  - right.
    split; [lia|].
    split; [|split; [|split]].
    + split; [lia|lia].
    + reflexivity.
    + intros j Hj.
      assert (Hj' : 0 <= j < k \/ j = k) by lia.
      destruct Hj' as [Hj_lt | Hj_eq].
      * destruct Hcases as [Hzero | Hpos].
        -- destruct Hzero as [Hk0 [Hbi Hbl]].
           subst k best_idx best.
           lia.
        -- destruct Hpos as [_ [_ [Hbest_eq [Hall_le _]]]].
           apply Hall_le in Hj_lt.
           lia.
      * subst j. lia.
    + intros j Hj.
      assert (Hj_range : 0 <= j < k) by lia.
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 [Hbi Hbl]].
        subst k best_idx best.
        lia.
      * destruct Hpos as [_ [_ [Hbest_eq [Hall_le Hall_lt]]]].
        assert (Hj_cases : j < best_idx \/ best_idx <= j < k) by lia.
        destruct Hj_cases as [Hj_lt_bi | Hj_ge_bi].
        -- assert (Hj_lt_bi_range : 0 <= j < best_idx) by lia.
           apply Hall_lt in Hj_lt_bi_range. lia.
        -- assert (Hj_ge_bi_range : 0 <= j < k) by lia.
           apply Hall_le in Hj_ge_bi_range. lia.
Qed.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  unfold longest_entail_wit_1.
  pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial.
      apply longest_prefix_z_12_zero.
      unfold rows_well_formed_12 in PreH4.
      destruct PreH4 as [Hlen_eq _].
      rewrite Hlen_eq.
      exact PreH2.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  unfold longest_entail_wit_2.
  pre_process.
  eexists.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings strings_size_pre i ?row_ptr rows).
    cancel (data_at (strings + i * sizeof(PTR)) char_PTR ?row_ptr).
    cancel (CharArray.full ?row_ptr ((row_len_z_12 (Znth i rows nil)) + 1)
              (app (row_payload_z_12 (Znth i rows nil)) (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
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
Qed.

Lemma proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Proof.
  unfold longest_entail_wit_4_1.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings strings_size_pre rows).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial.
      subst retval.
      unfold rows_well_formed_12 in PreH12.
      destruct PreH12 as [Hlen_eq _].
      rewrite <- Hlen_eq.
      apply longest_prefix_z_12_step_gt; auto.
      rewrite Hlen_eq.
      exact PreH5.
Qed.

Lemma proof_of_longest_entail_wit_4_2 : longest_entail_wit_4_2.
Proof.
  unfold longest_entail_wit_4_2.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings strings_size_pre rows).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial.
      subst retval.
      unfold rows_well_formed_12 in PreH12.
      destruct PreH12 as [Hlen_eq _].
      rewrite <- Hlen_eq.
      apply longest_prefix_z_12_step_le; auto.
      rewrite Hlen_eq.
      exact PreH5.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  unfold longest_entail_wit_5.
  aggressive_pre_process.
  Exists row_ptr.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings strings_size_pre best_idx row_ptr rows).
    cancel (data_at (strings + best_idx * sizeof(PTR)) char_PTR row_ptr).
    cancel (CharArray.full row_ptr (Zlength (Znth best_idx rows nil)) (Znth best_idx rows nil)).
  - split_pures.
    + dump_pre_spatial.
      unfold longest_prefix_z_12 in PreH12.
      destruct PreH12 as [Hkrange Hcases].
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 [Hbi _]]. lia.
      * destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
    + dump_pre_spatial.
      unfold longest_prefix_z_12 in PreH12.
      destruct PreH12 as [Hkrange Hcases].
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 [Hbi _]]. lia.
      * destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial.
      unfold longest_prefix_z_12 in PreH12.
      destruct PreH12 as [Hkrange Hcases].
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 [Hbi Hbl]].
        subst k.
        unfold rows_well_formed_12 in PreH10.
        destruct PreH10 as [Hlen_eq _].
        rewrite Hlen_eq.
        apply longest_prefix_z_12_zero.
        lia.
      * destruct Hpos as [Hkpos [Hbi_range [Hbest_eq [Hall_le Hall_lt]]]].
        unfold longest_prefix_z_12.
        split.
        -- unfold rows_well_formed_12 in PreH10.
           destruct PreH10 as [Hlen_eq _].
           rewrite Hlen_eq.
           apply Hkrange.
        -- right.
           split; [|split; [|split; [|split]]].
           ++ lia.
           ++ apply Hbi_range.
           ++ exact Hbest_eq.
           ++ apply Hall_le.
           ++ apply Hall_lt.
Qed.

Lemma proof_of_longest_return_wit_1 : longest_return_wit_1.
Proof.
  unfold longest_return_wit_1.
  aggressive_pre_process.
  right.
  Exists row_ptr best_idx_2.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre best_idx_2 row_ptr rows).
    cancel (data_at (strings_pre + best_idx_2 * sizeof(PTR)) char_PTR row_ptr).
    cancel (CharArray.full row_ptr (Zlength (Znth best_idx_2 rows nil)) (Znth best_idx_2 rows nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold longest_prefix_z_12 in PreH9.
      destruct PreH9 as [Hkrange Hcases].
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 _]. lia.
      * destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
    + dump_pre_spatial.
      unfold longest_prefix_z_12 in PreH9.
      destruct PreH9 as [Hkrange Hcases].
      destruct Hcases as [Hzero | Hpos].
      * destruct Hzero as [Hk0 _]. lia.
      * destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_12_spec_some_z, problem_12_spec.
      right.
      exists (row_string_z_12 (Znth best_idx_2 rows nil)).
      exists best_idx_2.
      split; [reflexivity|].
      split; [|split; [|split]].
      * unfold rows_to_strings_z_12.
        rewrite map_length.
        unfold rows_well_formed_12 in PreH7.
        destruct PreH7 as [Hlen_eq _].
        rewrite Hlen_eq.
        lia.
      * unfold rows_to_strings_z_12.
        rewrite map_length.
        unfold rows_well_formed_12 in PreH7.
        destruct PreH7 as [Hlen_eq _].
        rewrite Hlen_eq.
        unfold longest_prefix_z_12 in PreH9.
        destruct PreH9 as [Hkrange Hcases].
        destruct Hcases as [Hzero | Hpos].
        -- destruct Hzero as [Hk0 _]. lia.
        -- destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
      * unfold rows_to_strings_z_12.
        rewrite nth_error_map.
        rewrite Znth_nth_error.
        -- reflexivity.
        -- unfold rows_well_formed_12 in PreH7.
           destruct PreH7 as [Hlen_eq _].
           rewrite Hlen_eq.
           unfold longest_prefix_z_12 in PreH9.
           destruct PreH9 as [Hkrange Hcases].
           destruct Hcases as [Hzero | Hpos].
           ++ destruct Hzero as [Hk0 _]. lia.
           ++ destruct Hpos as [Hkpos [Hbi_range _]]. apply Hbi_range.
      * split.
        -- intros j Hj.
           unfold rows_to_strings_z_12.
           rewrite map_length in Hj.
           unfold rows_well_formed_12 in PreH7.
           destruct PreH7 as [Hlen_eq _].
           rewrite Hlen_eq in Hj.
           assert (Hj_range : 0 <= j < strings_size_pre) by lia.
           exists (row_string_z_12 (Znth j rows nil)).
           intros Hnth.
           rewrite nth_error_map in Hnth.
           apply nth_error_some_nth in Hnth.
           rewrite Hnth.
           unfold row_string_z_12.
           admit.
        -- intros j Hj.
           unfold rows_to_strings_z_12.
           rewrite map_length.
           unfold rows_well_formed_12 in PreH7.
           destruct PreH7 as [Hlen_eq _].
           rewrite Hlen_eq.
           assert (Hj_range : 0 <= j < best_idx_2) by lia.
           exists (row_string_z_12 (Znth j rows nil)).
           intros Hnth.
           rewrite nth_error_map in Hnth.
           apply nth_error_some_nth in Hnth.
           rewrite Hnth.
           unfold row_string_z_12.
           admit.
Admitted.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  unfold longest_return_wit_2.
  pre_process.
  left.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_12_spec_none_z, problem_12_spec.
      left.
      unfold rows_to_strings_z_12.
      unfold rows_well_formed_12 in PreH4.
      destruct PreH4 as [Hlen_eq _].
      rewrite Hlen_eq.
      split; auto.
Qed.
