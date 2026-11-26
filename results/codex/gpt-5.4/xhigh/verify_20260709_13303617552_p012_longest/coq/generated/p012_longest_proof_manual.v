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
From SimpleC.EE.CAV.verify_20260709_13303617552_p012_longest Require Import p012_longest_goal.
From SimpleC.EE.CAV.verify_20260709_13303617552_p012_longest Require Import p012_longest_proof_auto.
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
  pre_process_default.
  Left.
  pose proof PreH4 as [Hrows _].
  assert (Hprefix0 : longest_prefix_z_12 rows 0 (-1) (-1)).
  {
    unfold longest_prefix_z_12.
    rewrite Hrows.
    split; [lia |].
    left; lia.
  }
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_2_1 : longest_entail_wit_2_1.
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

Lemma proof_of_longest_entail_wit_2_2 : longest_entail_wit_2_2.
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

Lemma proof_of_longest_entail_wit_4 : longest_entail_wit_4.
Proof.
  right.
  pre_process_default.
  destruct PreH12 as [_ Hall].
  pose proof (Hall i ltac:(lia)) as [Hrow [_ _]].
  rewrite Hrow at 1 2.
  replace
    (string_length (row_payload_z_12 (Znth i rows nil)) + 1)
    with
    (Zlength (c_string (row_payload_z_12 (Znth i rows nil)))).
  2: {
    unfold string_length, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  }
  cancel.
Qed.

Lemma proof_of_longest_entail_wit_5 : longest_entail_wit_5.
Proof.
  right.
  pre_process_default.
  destruct PreH13 as [_ Hall].
  pose proof (Hall i ltac:(lia)) as [_ [_ Hlt]].
  pose proof (string_length_nonneg
    (row_payload_z_12 (Znth i rows nil))) as Hnonneg.
  unfold row_len_z_12 in *.
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_6_1 : longest_entail_wit_6_1.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - pose proof PreH13 as [Hrows Hall].
    pose proof (Hall i ltac:(lia)) as [Hshape [_ _]].
    assert (Hlenstore :
      string_length (row_payload_z_12 (Znth i rows nil)) + 1 =
      Zlength (c_string (row_payload_z_12 (Znth i rows nil)))).
    {
      unfold string_length, c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hlenstore.
    rewrite <- Hshape.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows
      (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
      (CharArray.full row_ptr
        (Zlength (Znth i rows nil))
        (Znth i rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - pose proof PreH13 as [Hrows _].
    assert (Hbest_idx_nonneg : 0 <= best_idx).
    {
      unfold longest_prefix_z_12 in PreH15.
      destruct PreH15 as [[_ _] [Hbase | Hstep]].
      - destruct Hbase as [HiEq [HidxEq HbestEq]].
        subst.
        lia.
      - destruct Hstep as [_ [[Hidx0 _] _]].
        lia.
    }
    assert (Hbest_idx_le : best_idx <= i).
    {
      unfold longest_prefix_z_12 in PreH15.
      destruct PreH15 as [[_ _] [Hbase | Hstep]].
      - destruct Hbase as [HiEq [HidxEq HbestEq]].
        subst.
        lia.
      - destruct Hstep as [_ [[_ HidxLt] _]].
        lia.
    }
    assert (Hprefix_next : longest_prefix_z_12 rows (i + 1) best_idx best).
    {
      unfold longest_prefix_z_12 in PreH15 |- *.
      destruct PreH15 as [[Hi0 Hik] [Hbase | Hstep]].
      - destruct Hbase as [HiEq [HidxEq HbestEq]].
        subst.
        lia.
      - destruct Hstep as [HiPos [[Hidx0 HidxLt] [HbestEq [Hall1 Hall2]]]].
        split.
        + rewrite Hrows.
          lia.
        + right.
          split; [lia |].
          split; [lia |].
          split; [exact HbestEq |].
          split.
          * intros j Hj.
            assert (j < i \/ j = i) by lia.
            destruct H as [Hlt | ->].
            -- apply Hall1; lia.
            -- rewrite <- PreH16.
               lia.
          * intros j Hj.
            apply Hall2; lia.
    }
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_6_2 : longest_entail_wit_6_2.
Proof.
  right.
  pre_process_default.
  split_pure_spatial.
  - pose proof PreH13 as [Hrows Hall].
    pose proof (Hall i ltac:(lia)) as [Hshape [_ _]].
    assert (Hlenstore :
      string_length (row_payload_z_12 (Znth i rows nil)) + 1 =
      Zlength (c_string (row_payload_z_12 (Znth i rows nil)))).
    {
      unfold string_length, c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hlenstore.
    rewrite <- Hshape.
    pose proof (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows
      (Znth i rows nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil))
      (Znth i rows nil)) with
      (CharArray.full row_ptr
        (Zlength (Znth i rows nil))
        (Znth i rows nil)) in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
  - pose proof PreH13 as Hwf_rows.
    destruct Hwf_rows as [Hrows _].
    assert (Hprefix_next : longest_prefix_z_12 rows (i + 1) i len).
    {
      unfold longest_prefix_z_12 in PreH15 |- *.
      destruct PreH15 as [[Hi0 Hik] [Hbase | Hstep]].
      - destruct Hbase as [HiEq [HidxEq HbestEq]].
        subst i best_idx best.
        split.
        + rewrite Hrows.
          lia.
        + right.
          split; [lia |].
          split; [lia |].
          split; [exact PreH16 |].
          split.
          * intros j Hj.
            assert (j = 0) by lia.
            subst j.
            rewrite PreH16.
            lia.
          * intros j Hj.
            lia.
      - destruct Hstep as [HiPos [[Hidx0 HidxLt] [HbestEq [Hall1 Hall2]]]].
        split.
        + rewrite Hrows.
          lia.
        + right.
          split; [lia |].
          split; [lia |].
          split; [exact PreH16 |].
          split.
          * intros j Hj.
            assert (j < i \/ j = i) by lia.
            destruct H as [Hlt | ->].
            -- pose proof (Hall1 j ltac:(lia)) as Hjbest.
               lia.
            -- rewrite PreH16.
               lia.
          * intros j Hj.
            pose proof (Hall1 j ltac:(lia)) as Hjbest.
            lia.
    }
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_7 : longest_entail_wit_7.
Proof.
  right.
  pre_process_default.
  pose proof PreH14 as Hprefix_keep.
  unfold longest_prefix_z_12 in PreH14.
  destruct PreH14 as [[_ _] [Hbase | Hstep]].
  - destruct Hbase as [HiEq [HidxEq HbestEq]].
    lia.
  - destruct Hstep as [HiPos [[Hidx0 HidxLt] [HbestEq _]]].
    assert (HidxBound : best_idx < strings_size_pre) by lia.
    repeat first
      [ exact PreH12
      | exact PreH13
      | exact Hprefix_keep
      | exact H
      | assumption
      | split ].
    all: unfold coq_prop in *; simpl in *; lia.
Qed.

Lemma proof_of_longest_entail_wit_8 : longest_entail_wit_8.
Proof.
  left.
  pre_process_default.
  assert (Hbest_nonneg : 0 <= best).
  {
    rewrite PreH18.
    unfold row_len_z_12.
    apply string_length_nonneg.
  }
  pose proof PreH12 as [Hrows Hwf_rows].
  assert (Hi_rows : i = Zlength rows).
  {
    rewrite Hrows in *.
    lia.
  }
  pose proof PreH14 as Hprefix_inv.
  unfold longest_prefix_z_12 in Hprefix_inv.
  destruct Hprefix_inv as [[_ _] [Hprefix_base | Hprefix_step]].
  - lia.
  - destruct Hprefix_step as [HiPos [[Hidx0 HidxLt] [HbestEq [Hall1 Hall2]]]].
    assert (Hstrlen_nat :
      forall l, String.length (string_of_list_z_12 l) = length l).
    {
      intros l.
      induction l as [|a l IH]; simpl.
      - reflexivity.
      - rewrite IH.
        reflexivity.
    }
    assert (Hrow_string_len :
      forall row, Z.of_nat (String.length (row_string_z_12 row)) = row_len_z_12 row).
    {
      intros row.
      unfold row_string_z_12, row_len_z_12, string_length.
      rewrite Hstrlen_nat.
      rewrite Zlength_correct.
      reflexivity.
    }
    assert (Hnth_row_string :
      forall j,
        0 <= j < Zlength rows ->
        nth_error (rows_to_strings_z_12 rows) (Z.to_nat j) =
        Some (row_string_z_12 (Znth j rows nil))).
    {
      intros j Hj.
      unfold rows_to_strings_z_12, Znth.
      rewrite nth_error_map.
      rewrite nth_error_nth' with (d := nil).
      - reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Hall1_full :
      forall j,
        0 <= j < Zlength rows ->
        row_len_z_12 (Znth j rows nil) <= best).
    {
      intros j Hj.
      apply Hall1.
      rewrite Hi_rows.
      exact Hj.
    }
    assert (Hspec : problem_12_spec_some_z rows best_idx).
    {
      unfold problem_12_spec_some_z, problem_12_spec, rows_to_strings_z_12.
      right.
      exists (row_string_z_12 (Znth best_idx rows nil)), (Z.to_nat best_idx).
      split.
      { reflexivity. }
      split.
      { rewrite length_map.
        apply Nat2Z.inj_lt.
        simpl.
        rewrite <- Zlength_correct.
        rewrite Hrows.
        lia.
      }
      split.
      { apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite length_map.
        rewrite <- Zlength_correct.
        lia.
      }
      split.
      { apply Hnth_row_string.
        rewrite Hrows.
        lia.
      }
      split.
      - intros j Hj.
        exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
        intro Hnth.
        assert (Hjz : 0 <= Z.of_nat j < Zlength rows).
        {
          split; [lia |].
          rewrite length_map in Hj.
          apply Nat2Z.inj_lt in Hj.
          rewrite <- Zlength_correct in Hj.
          exact Hj.
        }
        pose proof (Hnth_row_string (Z.of_nat j) Hjz) as Hnthj.
        unfold rows_to_strings_z_12 in Hnthj.
        rewrite Nat2Z.id in Hnthj.
        rewrite Hnthj in Hnth.
        inversion Hnth; subst.
        pose proof (Hall1_full (Z.of_nat j) Hjz) as Hlen_bound.
        apply Nat2Z.inj_le.
        rewrite (Hrow_string_len (Znth (Z.of_nat j) rows nil)).
        rewrite (Hrow_string_len (Znth best_idx rows nil)).
        exact Hlen_bound.
      - intros j Hj.
        exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
        intro Hnth.
        assert (Hjz : 0 <= Z.of_nat j < Zlength rows).
        {
          assert (Hj_best : Z.of_nat j < best_idx).
          {
            apply Nat2Z.inj_lt in Hj.
            rewrite Z2Nat.id in Hj by lia.
            exact Hj.
          }
          split; [lia |].
          rewrite Hrows.
          lia.
        }
        pose proof (Hnth_row_string (Z.of_nat j) Hjz) as Hnthj.
        unfold rows_to_strings_z_12 in Hnthj.
        rewrite Nat2Z.id in Hnthj.
        rewrite Hnthj in Hnth.
        inversion Hnth; subst.
        assert (Hjbest : 0 <= Z.of_nat j < best_idx).
        {
          apply Nat2Z.inj_lt in Hj.
          rewrite Z2Nat.id in Hj by lia.
          lia.
        }
        pose proof (Hall2 (Z.of_nat j) Hjbest) as Hlen_bound.
        apply Nat2Z.inj_lt.
        rewrite (Hrow_string_len (Znth (Z.of_nat j) rows nil)).
        rewrite (Hrow_string_len (Znth best_idx rows nil)).
        exact Hlen_bound.
    }
    sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
      strings_pre best_idx strings_size_pre rows).
    + dump_pre_spatial; lia.
    + Intros row_ptr.
      Exists row_ptr.
      unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      change (CharPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth best_idx rows nil))
        (Znth best_idx rows nil)) with
        (CharArray.full row_ptr
          (Zlength (Znth best_idx rows nil))
          (Znth best_idx rows nil)).
      entailer!.
Qed.

Lemma proof_of_longest_return_wit_2 : longest_return_wit_2.
Proof.
  left.
  pre_process_default.
  subst strings_size_pre.
  destruct PreH4 as [Hrows _].
  apply Zlength_nil_inv in Hrows.
  subst rows.
  unfold problem_12_spec_none_z, problem_12_spec, rows_to_strings_z_12.
  unfold coq_prop; simpl.
  repeat split; try reflexivity; try assumption.
  left; auto.
Qed.

Lemma proof_of_longest_partial_solve_wit_1_pure : longest_partial_solve_wit_1_pure.
Proof.
  right.
  pre_process_default.
  destruct PreH22 as [_ Hall].
  pose proof (Hall i ltac:(lia)) as [_ [Hvalid Hlt]].
  entailer!.
Qed.
