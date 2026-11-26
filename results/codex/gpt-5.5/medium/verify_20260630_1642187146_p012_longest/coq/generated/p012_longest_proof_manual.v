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
From SimpleC.EE.CAV.verify_20260630_1642187146_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260630_1642187146_p012_longest Require Import p012_longest_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.
Local Open Scope sac.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold longest_prefix_z_12; split.
    + rewrite Zlength_correct; lia.
    + left; repeat split; lia.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  pre_process_default.
  pose proof PreH5 as Hwf_all.
  destruct Hwf_all as [_ Hwf].
  specialize (Hwf i ltac:(lia)).
  destruct Hwf as [Hrow [Hvalid Hlt]].
  assert (Hlen: Zlength (Znth i rows nil) =
           string_length (row_payload_z_12 (Znth i rows nil)) + 1).
  { rewrite Hrow at 1. unfold c_string, string_length.
    rewrite Zlength_app. change (Zlength (0 :: nil)) with 1. lia. }
  assert (Hfull:
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil) =
    CharArray.full row_ptr
      (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_12 (Znth i rows nil)))).
  { f_equal; [exact Hlen | exact Hrow]. }
  unfold store_string.
  rewrite Hfull.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel ((strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr
      (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_12 (Znth i rows nil)))).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  pre_process_default.
  assert (Hrow: Znth i rows nil = c_string (row_payload_z_12 (Znth i rows nil))).
  { pose proof PreH10 as Hwf_all.
    destruct Hwf_all as [_ Hwf].
    specialize (Hwf i ltac:(lia)).
    destruct Hwf as [Hrow _].
    exact Hrow. }
  assert (Hlen: Zlength (Znth i rows nil) =
           string_length (row_payload_z_12 (Znth i rows nil)) + 1).
  { rewrite Hrow at 1. unfold c_string, string_length.
    rewrite Zlength_app. change (Zlength (0 :: nil)) with 1. lia. }
  assert (Hfull:
    CharArray.full row_ptr
      (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_12 (Znth i rows nil))) =
    CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  { f_equal; [symmetry; exact Hlen | symmetry; exact Hrow]. }
  unfold store_string.
  rewrite Hfull.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel ((strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_longest_entail_wit_5_1 : longest_entail_wit_5_1.
Proof.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold longest_prefix_z_12 in *.
    destruct PreH7 as [Hrows_len _].
    destruct PreH9 as [_ Hprefix].
    split; [lia |].
    right.
    destruct Hprefix as [[Hi0 [Hbest_idx Hbest]] |
                         [Hi_pos [Hbest_idx_range [Hbest [Hall Hstrict]]]]].
    + subst.
      assert (0 <= row_len_z_12 (Znth 0 rows nil)).
      { unfold row_len_z_12, string_length.
        apply Zlength_nonneg. }
      lia.
    + split; [lia |].
      split; [lia |].
      split; [exact Hbest |].
      split.
      * intros j Hj.
        destruct (Z_lt_ge_dec j i) as [Hji | Hji].
        -- apply Hall; lia.
        -- assert (j = i) by lia. subst. lia.
      * intros j Hj.
        apply Hstrict; lia.
Qed.

Lemma proof_of_longest_entail_wit_5_2 : longest_entail_wit_5_2.
Proof.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows nil)) (Znth i rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows nil))
      (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold longest_prefix_z_12 in *.
    destruct PreH7 as [Hrows_len _].
    destruct PreH9 as [_ Hprefix].
    split; [lia |].
    right.
    split; [lia |].
    split; [lia |].
    split.
    + match goal with
      | H : len = row_len_z_12 (Znth i rows nil) |- _ => exact H
      end.
    + split.
      * intros j Hj.
      destruct (Z_lt_ge_dec j i) as [Hji | Hji].
      -- destruct Hprefix as [[Hi0 _] |
                              [Hi_pos [Hbest_idx_range [Hbest [Hall Hstrict]]]]].
         ++ lia.
         ++ specialize (Hall j ltac:(lia)). lia.
      -- assert (j = i) by lia. subst. lia.
      * intros j Hj.
        destruct Hprefix as [[Hi0 _] |
                             [Hi_pos [Hbest_idx_range [Hbest [Hall Hstrict]]]]].
        -- lia.
        -- specialize (Hall j ltac:(lia)). lia.
Qed.

Lemma proof_of_longest_entail_wit_7 : longest_entail_wit_7.
Proof.
  pre_process.
  assert (Hi_eq : i = strings_size_pre) by lia.
  subst i.
  assert (Hrow_string_len : forall row,
    String.length (row_string_z_12 row) = Z.to_nat (row_len_z_12 row)).
  {
    intro row.
    assert (Hlen_string : forall l,
      String.length (string_of_list_z_12 l) = Datatypes.length l).
    {
      induction l; simpl; auto.
    }
    unfold row_string_z_12, row_len_z_12, string_length.
    rewrite Hlen_string.
    rewrite Zlength_correct.
    lia.
  }
  assert (Hspec : problem_12_spec_some_z rows best_idx).
  {
    destruct PreH6 as [Hzrows _].
    unfold problem_12_spec_some_z, problem_12_spec, rows_to_strings_z_12.
    unfold longest_prefix_z_12 in PreH8.
    destruct PreH8 as [Hkrange Hcases].
    destruct Hcases as [[Hzero _] |
                        [Hpos [Hbestidx [Hbest [Hall Hstrict]]]]]; try lia.
    assert (Hzrows_eq : Zlength rows = strings_size_pre) by exact Hzrows.
    assert (Hbest_eq : best = row_len_z_12 (Znth best_idx rows nil)) by exact Hbest.
    right.
    exists (row_string_z_12 (Znth best_idx rows nil)).
    exists (Z.to_nat best_idx).
    repeat split.
    - rewrite map_length. rewrite Zlength_correct in Hzrows. lia.
    - rewrite map_length. rewrite Zlength_correct in Hzrows. lia.
    - rewrite nth_error_nth' with (d := row_string_z_12 nil).
      + rewrite map_nth.
        unfold Znth.
        reflexivity.
      + rewrite map_length. rewrite Zlength_correct in Hzrows. lia.
    - intros j Hj.
      exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
      intro Hnth.
      assert (Hnthj :
        nth_error (map row_string_z_12 rows) j =
        Some (row_string_z_12 (Znth (Z.of_nat j) rows nil))).
      {
        rewrite nth_error_nth' with (d := row_string_z_12 nil).
        - rewrite map_nth.
          unfold Znth.
          replace (Z.to_nat (Z.of_nat j)) with j by lia.
          reflexivity.
        - exact Hj.
      }
      rewrite Hnthj in Hnth.
      inversion Hnth; subst; clear Hnth.
      rewrite !Hrow_string_len.
      apply Z2Nat.inj_le.
      + unfold row_len_z_12, string_length. apply Zlength_nonneg.
      + unfold row_len_z_12, string_length. apply Zlength_nonneg.
      + apply Hall.
        assert (Z.of_nat j < Zlength rows).
        { rewrite Zlength_correct. rewrite map_length in Hj. lia. }
        lia.
    - intros j Hj.
      exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
      intro Hnth.
      assert (Hnthj :
        nth_error (map row_string_z_12 rows) j =
        Some (row_string_z_12 (Znth (Z.of_nat j) rows nil))).
      {
        rewrite nth_error_nth' with (d := row_string_z_12 nil).
        - rewrite map_nth.
          unfold Znth.
          replace (Z.to_nat (Z.of_nat j)) with j by lia.
          reflexivity.
        - rewrite map_length.
          rewrite Zlength_correct in Hzrows.
          lia.
      }
      rewrite Hnthj in Hnth.
      inversion Hnth; subst; clear Hnth.
      rewrite !Hrow_string_len.
      apply Z2Nat.inj_lt.
      + unfold row_len_z_12, string_length. apply Zlength_nonneg.
      + unfold row_len_z_12, string_length. apply Zlength_nonneg.
      + apply Hstrict. lia.
  }
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_longest_entail_wit_8 : longest_entail_wit_8.
Proof.
  left.
  pre_process_default.
  unfold longest_prefix_z_12 in PreH5.
  destruct PreH5 as [_ Hprefix].
  destruct Hprefix as [[Hzero _] | [Hpos [Hbestidx _]]]; try lia.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre best_idx strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth best_idx rows nil)) (Znth best_idx rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth best_idx rows nil))
        (Znth best_idx rows nil)).
    entailer!.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  pre_process.
  assert (Hnone : problem_12_spec_none_z rows).
  {
    destruct PreH4 as [Hzrows _].
    unfold problem_12_spec_none_z, problem_12_spec, rows_to_strings_z_12.
    left.
    split.
    - destruct rows as [| row rows']; [reflexivity |].
      rewrite (Zlength_cons (A := list Z) row rows') in Hzrows.
      pose proof (Zlength_nonneg rows').
      lia.
    - reflexivity.
  }
  Left.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.
