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
From SimpleC.EE.CAV.verify_20260707_01543228776_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260707_01543228776_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p012_longest.
Require Import ListLib.Base.Positional.
Local Open Scope sac.

(* wit_1_split_goal_1: longest_prefix_z_12(rows, 0, -1, -1) *)
Lemma proof_of_longest_entail_wit_1_split_goal_1 : longest_entail_wit_1_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold longest_prefix_z_12, rows_well_formed_12 in *.
  destruct PreH4 as [HL HW].
  split; [lia | left; split; auto].
Qed.

(* wit_1: loop entry invariant *)
Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  right. pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold longest_prefix_z_12, rows_well_formed_12 in *.
    destruct PreH4 as [HL HW].
    split; [lia | left; split; auto].
Qed.

(* wit_2_split_goal_spatial: CharArray.full with different defaults *)
Lemma proof_of_longest_entail_wit_2_split_goal_spatial : longest_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
  assert (Heq: Znth i rows __default__List_Z = Znth i rows (@nil Z)).
  { unfold Znth. apply nth_indep.
    unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
    rewrite Zlength_correct in HL. lia. }
  rewrite Heq.
  cancel (CharArray.full row_ptr_2 (Zlength (Znth i rows nil)) (Znth i rows nil)).
Qed.

(* wit_2: split CharPtrArray2.full into missing_i + data_at + CharArray.full *)
Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  left. pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  - split; assumption.
  - Intros row_ptr. Exists row_ptr.
    split_pure_spatial; [
      cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows);
      unfold StorePtrAsElement.storeA; rewrite sizeof_ptr;
      entailer!
    | split_pures; try dump_pre_spatial; repeat (try assumption; try lia) ].
Qed.

(* wit_4_split_goal_1: 0 <= retval where retval = Zlength(row) - 1 *)
Lemma proof_of_longest_entail_wit_4_split_goal_1 : longest_entail_wit_4_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
  assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
  { apply HW. lia. }
  unfold c_string in Hrow.
  rewrite Hrow in PreH1, PreH2.
  rewrite !Zlength_correct in PreH1, PreH2.
  rewrite !length_app in PreH1, PreH2.
  simpl in *. lia.
Qed.

(* wit_4_split_goal_2: retval = row_len_z_12(row) *)
Lemma proof_of_longest_entail_wit_4_split_goal_2 : longest_entail_wit_4_split_goal_2.
Proof.
  pre_process. dump_pre_spatial.
  unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
  assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
  { apply HW. lia. }
  rewrite Hrow in PreH2.
  unfold c_string in PreH2.
  rewrite Zlength_correct in PreH2.
  rewrite length_app in PreH2. simpl in PreH2.
  rewrite Nat2Z.inj_add in PreH2. simpl in PreH2.
  assert (Hrl: row_len_z_12 (Znth i rows (@nil Z)) = Zlength (row_payload_z_12 (Znth i rows (@nil Z)))).
  { reflexivity. }
  rewrite Zlength_correct in Hrl.
  lia.
Qed.

(* wit_4_split_goal_3: app(row_payload_z_12(row), [0]) = row *)
Lemma proof_of_longest_entail_wit_4_split_goal_3 : longest_entail_wit_4_split_goal_3.
Proof.
  pre_process. dump_pre_spatial.
  unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
  assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
  { apply HW. lia. }
  symmetry. exact Hrow.
Qed.

(* wit_4: after strlen call *)
Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  right. pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try dump_pre_spatial.
    + unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
      assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
      { apply HW. lia. }
      unfold c_string in Hrow.
      rewrite Hrow in PreH1, PreH2.
      rewrite !Zlength_correct in PreH1, PreH2.
      rewrite !length_app in PreH1, PreH2.
      simpl in *. lia.
    + unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
      assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
      { apply HW. lia. }
      rewrite Hrow in PreH2. unfold c_string in PreH2.
      rewrite Zlength_correct in PreH2.
      rewrite length_app in PreH2. simpl in PreH2.
      rewrite Nat2Z.inj_add in PreH2. simpl in PreH2.
      assert (Hrl: row_len_z_12 (Znth i rows (@nil Z)) = Zlength (row_payload_z_12 (Znth i rows (@nil Z)))).
      { reflexivity. }
      rewrite Zlength_correct in Hrl. lia.
    + unfold rows_well_formed_12 in PreH9. destruct PreH9 as [HL HW].
      assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
      { apply HW. lia. }
      symmetry. exact Hrow.
Qed.

(* wit_5_1_split_goal_1: invariant preservation when len <= best *)
Lemma proof_of_longest_entail_wit_5_1_split_goal_1 : longest_entail_wit_5_1_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold longest_prefix_z_12, rows_well_formed_12 in *.
  destruct PreH10 as [HLwf _].
  destruct PreH9 as [Hk_range Hcase].
  destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
  - exfalso. destruct Hbase as [Hk0 Hbi_neg Hbest_neg].
    unfold row_len_z_12 in PreH3.
    unfold string_length in PreH3.
    destruct (Zlength (row_payload_z_12 (Znth i rows (@nil Z)))); lia.
  - split; [lia | right].
    repeat split; try lia; try assumption.
    + intros j Hj. destruct (Z.eq_dec j i).
      * subst j. rewrite <- PreH3. lia.
      * apply Hforall_le. lia.
Qed.

(* wit_5_1_split_goal_spatial: recombine array *)
Lemma proof_of_longest_entail_wit_5_1_split_goal_spatial : longest_entail_wit_5_1_split_goal_spatial.
Proof.
  pre_process.
  replace (CharPtrArray2.full strings_pre strings_size_pre rows)
    with (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows (@nil Z)) rows)).
  2: { assert (Hrr: replace_Znth i (Znth i rows (@nil Z)) rows = rows) by
       apply replace_Znth_Znth.
       rewrite Hrr. reflexivity. }
  sep_apply_r_atomic
    (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
  - dump_pre_spatial. split; assumption.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows);
    unfold StorePtrAsElement.storeA; rewrite sizeof_ptr;
    entailer!.
Qed.

(* wit_5_1: if-false branch (len <= best) *)
Lemma proof_of_longest_entail_wit_5_1 : longest_entail_wit_5_1.
Proof.
  right. pre_process.
  split_pure_spatial.
  - (* pure *)
    unfold longest_prefix_z_12, rows_well_formed_12 in *.
    destruct PreH10 as [HLwf _].
    destruct PreH9 as [Hk_range Hcase].
    destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
    + exfalso. destruct Hbase as [Hk0 Hbi_neg Hbest_neg].
      unfold row_len_z_12 in PreH3. unfold string_length in PreH3.
      destruct (Zlength (row_payload_z_12 (Znth i rows (@nil Z)))); lia.
    + split; [lia | right].
      repeat split; try lia; try assumption.
      intros j Hj. destruct (Z.eq_dec j i).
      * subst j. rewrite <- PreH3. lia.
      * apply Hforall_le. lia.
  - (* spatial *)
    replace (CharPtrArray2.full strings_pre strings_size_pre rows)
      with (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows (@nil Z)) rows)).
    2: { assert (Hrr: replace_Znth i (Znth i rows (@nil Z)) rows = rows) by
         (apply replace_Znth_Znth; unfold rows_well_formed_12 in PreH10; destruct PreH10 as [HL _]; rewrite Zlength_correct in HL. lia..
         rewrite Hrr. reflexivity. }
    sep_apply_r_atomic
      (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
    + dump_pre_spatial. split; assumption.
    + cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows);
      unfold StorePtrAsElement.storeA; rewrite sizeof_ptr;
      entailer!.
  - split_pures; try dump_pre_spatial; repeat (try assumption; try lia).
Qed.

(* wit_5_2_split_goal_1: invariant preservation when len > best *)
Lemma proof_of_longest_entail_wit_5_2_split_goal_1 : longest_entail_wit_5_2_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold longest_prefix_z_12, rows_well_formed_12 in *.
  destruct PreH10 as [HLwf _].
  destruct PreH9 as [Hk_range Hcase].
  destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
  - split; [lia | right].
    repeat split; try lia; try assumption.
    + intros j Hj. rewrite <- PreH3. lia.
    + intros j Hj. lia.
  - split; [lia | right].
    repeat split; try lia; try assumption.
    + intros j Hj. destruct (Z.eq_dec j i).
      * subst j. rewrite <- PreH3. lia.
      * assert (Hj_lt: j < i) by lia.
        specialize (Hforall_le j Hj_lt).
        assert (Hbest_ge: best = row_len_z_12 (Znth best_idx rows (@nil Z))) by assumption.
        rewrite <- PreH3. rewrite <- Hbest_ge. lia.
    + intros j Hj.
      assert (Hj_lt_bi: j < best_idx) by lia.
      specialize (Hforall_lt j Hj_lt_bi).
      assert (Hbest_ge: best = row_len_z_12 (Znth best_idx rows (@nil Z))) by assumption.
      rewrite <- PreH3. rewrite <- Hbest_ge. lia.
Qed.

(* wit_5_2_split_goal_spatial: recombine array *)
Lemma proof_of_longest_entail_wit_5_2_split_goal_spatial : longest_entail_wit_5_2_split_goal_spatial.
Proof.
  pre_process.
  replace (CharPtrArray2.full strings_pre strings_size_pre rows)
    with (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows (@nil Z)) rows)).
  2: { assert (Hrr: replace_Znth i (Znth i rows (@nil Z)) rows = rows) by
       (apply replace_Znth_Znth; unfold rows_well_formed_12 in PreH11; destruct PreH11 as [HL _]; rewrite Zlength_correct in HL. lia..
       rewrite Hrr. reflexivity. }
  sep_apply_r_atomic
    (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
  - dump_pre_spatial. split; assumption.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows);
    unfold StorePtrAsElement.storeA; rewrite sizeof_ptr;
    entailer!.
Qed.

(* wit_5_2: if-true branch (len > best) *)
Lemma proof_of_longest_entail_wit_5_2 : longest_entail_wit_5_2.
Proof.
  right. pre_process.
  split_pure_spatial.
  - unfold longest_prefix_z_12, rows_well_formed_12 in *.
    destruct PreH10 as [HLwf _].
    destruct PreH9 as [Hk_range Hcase].
    destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
    + split; [lia | right].
      repeat split; try lia; try assumption.
      * intros j Hj. rewrite <- PreH3. lia.
      * intros j Hj. lia.
    + split; [lia | right].
      repeat split; try lia; try assumption.
      * intros j Hj. destruct (Z.eq_dec j i).
        -- subst j. rewrite <- PreH3. lia.
        -- assert (Hj_lt: j < i) by lia.
          specialize (Hforall_le j Hj_lt).
          assert (Hbest_ge: best = row_len_z_12 (Znth best_idx rows (@nil Z))) by assumption.
          rewrite <- PreH3. rewrite <- Hbest_ge. lia.
      * intros j Hj.
        assert (Hj_lt_bi: j < best_idx) by lia.
        specialize (Hforall_lt j Hj_lt_bi).
        assert (Hbest_ge: best = row_len_z_12 (Znth best_idx rows (@nil Z))) by assumption.
        rewrite <- PreH3. rewrite <- Hbest_ge. lia.
  - replace (CharPtrArray2.full strings_pre strings_size_pre rows)
      with (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows (@nil Z)) rows)).
    2: { assert (Hrr: replace_Znth i (Znth i rows (@nil Z)) rows = rows) by
         (apply replace_Znth_Znth; unfold rows_well_formed_12 in PreH10; destruct PreH10 as [HL _]; rewrite Zlength_correct in HL. lia..
         rewrite Hrr. reflexivity. }
    sep_apply_r_atomic
      (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
    + dump_pre_spatial. split; assumption.
    + cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows);
      unfold StorePtrAsElement.storeA; rewrite sizeof_ptr;
      entailer!.
  - split_pures; try dump_pre_spatial; repeat (try assumption; try lia).
Qed.

(* wit_7: loop exit - derive spec from invariant *)
Lemma proof_of_longest_entail_wit_7 : longest_entail_wit_7.
Proof.
  right. pre_process.
  Exists row_ptr.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + lia.
    + (* 0 <= best_idx *)
      unfold longest_prefix_z_12 in *.
      destruct PreH2 as [Hk_range Hcase].
      destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
      * exfalso. destruct Hbase as [Hk0 _ _]. lia.
      * lia.
    + (* best_idx < strings_size_pre *)
      unfold longest_prefix_z_12 in *.
      destruct PreH2 as [Hk_range Hcase].
      destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
      * exfalso. destruct Hbase as [Hk0 _ _]. lia.
      * unfold rows_well_formed_12 in PreH8. destruct PreH8 as [HL _].
        rewrite HL in *. lia.
    + (* -1 <= best *)
      unfold longest_prefix_z_12 in *.
      destruct PreH2 as [Hk_range Hcase].
      destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
      * destruct Hbase as [_ _ _]. lia.
      * unfold row_len_z_12, string_length in Hbest_val.
        destruct (Zlength (row_payload_z_12 (Znth best_idx rows (@nil Z)))); lia.
    + (* 0 <= len *) assumption.
    + (* longest_prefix_z_12 rows strings_size_pre best_idx best *)
      unfold longest_prefix_z_12 in *.
      destruct PreH2 as [Hk_range Hcase].
      destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
      * exfalso. destruct Hbase as [Hk0 _ _]. lia.
      * unfold rows_well_formed_12 in PreH8. destruct PreH8 as [HL _].
        rewrite HL in *. split. assumption. right. split. assumption.
        split. assumption. split. assumption. split. assumption. split. assumption.
    + assumption.
    + assumption.
    + (* problem_12_spec_some_z rows best_idx *)
      unfold problem_12_spec_some_z, problem_12_spec.
      unfold rows_to_strings_z_12.
      exists (row_string_z_12 (Znth best_idx rows (@nil Z))).
      exists best_idx.
      split. reflexivity. split. lia.
      split.
      * unfold rows_well_formed_12 in PreH8. destruct PreH8 as [HL HW].
        assert (0 <= best_idx < Zlength rows) by (rewrite HL; split; [lia | lia]).
        rewrite <- HL.
        assert (nth_error rows best_idx = Some (Znth best_idx rows (@nil Z))).
        { apply Znth_nth_error. split; lia. }
        rewrite H. reflexivity.
      * split.
        { intros j Hj.
          assert (Hj_range: 0 <= j < strings_size_pre) by lia.
          unfold rows_well_formed_12 in PreH8. destruct PreH8 as [HL HW].
          assert (nth_error rows j = Some (Znth j rows (@nil Z))).
          { apply Znth_nth_error. rewrite HL. split; [lia | lia]. }
          rewrite H0.
          unfold longest_prefix_z_12 in *.
          destruct PreH2 as [Hk_range Hcase].
          destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
          * exfalso. destruct Hbase as [Hk0 _ _]. lia.
          * assert (Hsl_j: String.length (row_string_z_12 (Znth j rows (@nil Z))) = row_len_z_12 (Znth j rows (@nil Z))).
            { reflexivity. }
            assert (Hsl_best: String.length (row_string_z_12 (Znth best_idx rows (@nil Z))) = row_len_z_12 (Znth best_idx rows (@nil Z))).
            { reflexivity. }
            specialize (Hforall_le j).
            assert (0 <= j < strings_size_pre) by lia.
            specialize (Hforall_le H0).
            unfold row_len_z_12 in *.
            rewrite <- Hbest_val.
            assert (Hle: row_len_z_12 (Znth j rows (@nil Z)) <= best) by assumption.
            lia. }
        intros j Hj.
        unfold longest_prefix_z_12 in *.
        destruct PreH2 as [Hk_range Hcase].
        destruct Hcase as [Hbase | [Hpos [Hbi_range [Hbest_val [Hforall_le Hforall_lt]]]]].
        * exfalso. destruct Hbase as [Hk0 _ _]. lia.
        * assert (Hsl_j: String.length (row_string_z_12 (Znth j rows (@nil Z))) = row_len_z_12 (Znth j rows (@nil Z))).
          { reflexivity. }
          assert (Hsl_best: String.length (row_string_z_12 (Znth best_idx rows (@nil Z))) = row_len_z_12 (Znth best_idx rows (@nil Z))).
          { reflexivity. }
          specialize (Hforall_lt j).
          assert (0 <= j < best_idx) by lia.
          specialize (Hforall_lt H0).
          unfold row_len_z_12 in *.
          rewrite <- Hbest_val.
          assert (Hlt: row_len_z_12 (Znth j rows (@nil Z)) < best) by assumption.
          lia.
Qed.

(* return_wit_2: return 0 when strings_size == 0 *)
Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  left. pre_process.
  split_pures.
  - assumption.
  - reflexivity.
  - unfold problem_12_spec_none_z, problem_12_spec.
    left. split. reflexivity. reflexivity.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
Qed.

(* partial_solve_wit_1_pure_split_goal_1 *)
Lemma proof_of_longest_partial_solve_wit_1_pure_split_goal_1 : longest_partial_solve_wit_1_pure_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold rows_well_formed_12 in PreH18. destruct PreH18 as [HL HW].
  assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
  { apply HW. lia. }
  unfold c_string in Hrow. unfold row_payload_z_12.
  rewrite <- Hrow. reflexivity.
Qed.

(* partial_solve_wit_1_pure *)
Lemma proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Proof.
  right. pre_process. dump_pre_spatial.
  unfold rows_well_formed_12 in PreH18. destruct PreH18 as [HL HW].
  assert (Hrow: Znth i rows (@nil Z) = c_string (row_payload_z_12 (Znth i rows (@nil Z)))).
  { apply HW. lia. }
  unfold c_string in Hrow. unfold row_payload_z_12.
  rewrite <- Hrow. reflexivity.
Qed.
