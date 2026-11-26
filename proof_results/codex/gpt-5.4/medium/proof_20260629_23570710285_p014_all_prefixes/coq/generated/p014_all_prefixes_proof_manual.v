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
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260629_23570710285_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.proof_20260629_23570710285_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite (PtrArray.seg_empty retval_3 0 0).
  unfold store_string, prefix_rows_state_14, prefix_rows_14.
  simpl.
  entailer!.
  - apply string_length_nonneg.
  - rewrite PreH3. apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  rewrite <- PreH6.
  sep_apply_l_atomic (CharArray.full_split_to_full str_pre (i + 1) (n + 1) (c_string str_l)).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval (i + 1) (i + 2)).
    + dump_pre_spatial. lia.
    + unfold prefix_row_payload_14.
      split_pure_spatial.
      * cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
        cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
        cancel (PtrArray.seg data 0 i output_ptrs_2).
        cancel (PtrArray.undef_seg data i n).
        cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
        cancel (CharArray.full str_pre (i + 1) (sublist 0 (i + 1) (c_string str_l))).
        cancel (CharArray.full retval (i + 1) (sublist 0 (i + 1) (repeat 0 (i + 2)))).
        cancel (CharArray.undef_seg retval (i + 1) (i + 2)).
      * split_pures.
        -- dump_pre_spatial. exact PreH4.
        -- dump_pre_spatial. exact PreH3.
        -- dump_pre_spatial. exact PreH6.
        -- dump_pre_spatial. exact PreH7.
        -- dump_pre_spatial. exact PreH1.
        -- dump_pre_spatial. exact PreH8.
        -- dump_pre_spatial. exact PreH9.
        -- dump_pre_spatial. exact PreH10.
        -- dump_pre_spatial. exact PreH13.
        -- dump_pre_spatial. exact PreH14.
        -- dump_pre_spatial. exact PreH15.
        -- dump_pre_spatial.
           rewrite Zlength_sublist; lia.
        -- dump_pre_spatial.
           eapply all_ascii_sublist; try apply valid_string_all_ascii; eauto; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i n).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
    cancel (CharArray.full cur (i + 1) (prefix_row_payload_14 str_l i)).
    cancel (CharArray.undef_seg cur (i + 1) (i + 2)).
    rewrite PreH4.
    cancel (CharArray.full str_pre (string_length str_l + 1) (c_string str_l)).
  - split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
Qed.

Lemma proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string, prefix_row_14.
  rewrite CharArray.undef_seg_empty.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i n).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
    cancel (CharArray.full cur (i + 2) (c_string (prefix_row_payload_14 str_l i))).
    rewrite PreH5.
    cancel (CharArray.full str_pre (string_length str_l + 1) (c_string str_l)).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
Qed.

Lemma proof_of_all_prefixes_entail_wit_5 : all_prefixes_entail_wit_5.
Proof.
  pre_process.
  Exists (output_ptrs_2 ++ [cur]).
  Exists (output_rows_2 ++ [prefix_row_14 str_l i]).
  unfold store_string.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
    cancel (PtrArray.seg data 0 (i + 1) (output_ptrs_2 ++ [cur])).
    cancel (PtrArray.undef_seg data (i + 1) n).
    revert output_rows_2 PreH14 PreH15.
    induction output_ptrs_2 as [|p ps IH]; intros output_rows_2 Hrows Hptrs.
    + destruct output_rows_2 as [|row rs]; simpl in *; try lia.
      cancel (CharArray.full cur (i + 2) (prefix_row_14 str_l i)).
    + destruct output_rows_2 as [|row rs]; simpl in *; try lia.
      inversion Hptrs.
      simpl.
      cancel (CharArray.full p (Zlength row) row).
      apply IH; lia.
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial.
      unfold prefix_rows_state_14 in PreH10.
      destruct PreH10 as [Hrng Hstate].
      unfold prefix_rows_state_14, prefix_rows_14.
      split.
      * lia.
      * subst output_rows_2.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        rewrite map_app.
        simpl.
        f_equal.
        unfold prefix_row_14, prefix_row_payload_14.
        f_equal.
        rewrite firstn_all2.
        2: rewrite Zlength_correct; lia.
        reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH11.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH12.
      lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_7 : all_prefixes_entail_wit_7.
Proof.
  pre_process.
  assert (Hi : i = n) by lia.
  subst i.
  rewrite PtrArray.undef_seg_empty.
  Exists output_ptrs_2.
  Exists output_rows_2.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
    cancel (store_string str_pre str_l).
    cancel (PtrArray.seg data 0 n output_ptrs_2).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
  - split_pures.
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
      unfold prefix_rows_state_14 in PreH10.
      destruct PreH10 as [_ Hrows].
      subst output_rows_2.
      unfold problem_14_spec_z, problem_14_spec.
      destruct (Nat.eq_dec (String.length (string_of_list_z_14 str_l)) 0) as [Hz | Hnz].
      * left.
        split; auto.
        apply String.length_zero_iff_empty in Hz.
        assert (str_l = []).
        {
          destruct str_l as [|a tl]; auto.
          simpl in Hz. discriminate.
        }
        subst str_l.
        reflexivity.
      * right.
        split.
        { lia. }
        split.
        { unfold rows_to_strings_z_14, prefix_rows_14.
          rewrite map_length.
          rewrite map_length.
          rewrite prefix_payloads_nat_14.
          rewrite app_length.
          rewrite app_length.
          rewrite Nat2Z.id.
          rewrite <- PreH4.
          rewrite Z2Nat.id by apply string_length_nonneg.
          reflexivity. }
        intros k Hk.
        unfold rows_to_strings_z_14, row_string_z_14, row_payload_z_14.
        unfold prefix_rows_14.
        rewrite map_nth_inbounds with (d2 := "").
        2: rewrite map_length, prefix_payloads_nat_14; rewrite <- PreH4; rewrite Z2Nat.id by apply string_length_nonneg; lia.
        rewrite map_nth_inbounds with (d2 := []).
        2: rewrite prefix_payloads_nat_14; rewrite <- PreH4; rewrite Z2Nat.id by apply string_length_nonneg; lia.
        split.
        { rewrite String.length_string_of_list_ascii_of_z.
          rewrite firstn_length_le.
          lia.
          rewrite Zlength_correct, <- PreH4.
          rewrite Z2Nat.id by apply string_length_nonneg.
          lia. }
        { admit. }
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> n).
    cancel (store_string str_pre str_l).
    cancel (PtrArray.seg data_2 0 n output_ptrs_2).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
  - split_pures.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. rewrite PreH1. exact PreH9.
    + dump_pre_spatial. rewrite PreH1. exact PreH10.
    + dump_pre_spatial. exact PreH11.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. rewrite PreH4. apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite PreH2.
    apply string_length_nonneg.
  - dump_pre_spatial.
    rewrite PreH2.
    lia.
Qed.
