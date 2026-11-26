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
From SimpleC.EE.CAV.verify_20260709_15390217434_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260709_15390217434_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  pre_process.
  rewrite <- derivable1_orp_intros2.
  Exists (@nil Z).
  Exists (@nil (list Z)).
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 retval).
  rewrite (PtrArray.seg_empty retval_3 0 0).
  simpl prefix_rows_heap_14.
  split_pure_spatial.
  - unfold store_string.
    cancel (PtrArray.undef_seg retval_3 0 retval).
    cancel ((&((retval_2) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_3).
    cancel ((&((retval_2) # "<anonymous struct>" ->ₛ "size")) # Int |-> retval).
    cancel (CharArray.full str_pre (string_length str_l + 1) (c_string str_l)).
  - unfold prefix_rows_state_14, prefix_rows_14.
    simpl.
    split_pures; dump_pre_spatial; simpl; auto; try lia.
    1: (rewrite PreH3; apply string_length_nonneg).
    1: (rewrite PreH3; apply string_length_nonneg).
    split.
    + split; [lia | apply string_length_nonneg].
    + reflexivity.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2_1 : all_prefixes_entail_wit_2_1.
Proof.
  left.
  pre_process.
  subst i cur.
  Exists (sublist 1 (n + 1) (c_string str_l)).
  Exists output_ptrs_2.
  Exists output_rows_2.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval 1 2).
  1: (split_pures; dump_pre_spatial; lia).
  sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 1).
  replace (retval + 0 * sizeof(CHAR)) with retval by lia.
  replace (1 - 0) with 1 by lia.
  rewrite PreH8.
  replace (string_length str_l + 1) with (n + 1) by lia.
  rewrite (CharArray.full_split_to_full str_pre 1 (n + 1) (c_string str_l)) by lia.
  assert (Hhead : sublist 0 1 (c_string str_l) = prefix_row_payload_14 str_l 0).
  {
    unfold prefix_row_payload_14, c_string in *.
    apply sublist_split_app_l.
    - lia.
    - unfold string_length in PreH8.
      lia.
  }
  rewrite Hhead.
  replace (n + 1 - 1) with n by lia.
  rewrite PreH8.
  replace (0 + 1) with 1 by lia.
  replace (0 + 2) with 2 by lia.
  replace (string_length str_l - 0) with (string_length str_l) by lia.
  split_pure_spatial.
  - cancel; try lia; try reflexivity.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold c_string, string_length in *.
      rewrite Zlength_sublist.
      2: {
        rewrite Zlength_app.
        simpl.
        assert (Hlen : Zlength str_l = n).
        {
          unfold string_length in PreH8.
          lia.
        }
        rewrite Hlen.
        change (Zlength (0 :: nil)) with 1.
        lia.
      }
      assert (Hlen : Zlength str_l = n).
      {
        unfold string_length in PreH8.
        lia.
      }
      rewrite Hlen.
      lia.
    + unfold prefix_row_payload_14.
      unfold prefix_row_payload_14 in Hhead.
      rewrite <- Hhead.
      assert (Hc_len : n + 1 = Zlength (c_string str_l)).
      {
        unfold c_string.
        rewrite Zlength_app.
        change (Zlength (0 :: nil)) with 1.
        assert (Hlen : Zlength str_l = n).
        {
          unfold string_length in PreH8.
          lia.
        }
        rewrite Hlen.
        lia.
      }
      rewrite <- (sublist_self (c_string str_l) (n + 1)) at 1 by exact Hc_len.
      rewrite (sublist_split 0 (n + 1) 1 (c_string str_l)) by lia.
      rewrite PreH8.
      reflexivity.
    + unfold valid_string, all_ascii in PreH4 |- *.
      destruct PreH4 as [Hascii _].
      unfold prefix_row_payload_14.
      intros j Hj.
      assert (Hbound : 0 <= 1 /\ 1 <= Zlength str_l).
      {
        unfold string_length in PreH8.
        lia.
      }
      assert (Hj' : 0 <= j < 1).
      {
        rewrite Zlength_sublist0 in Hj by exact Hbound.
        exact Hj.
      }
      rewrite Znth_sublist0 by exact Hj'.
      apply Hascii.
      lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2_2 : all_prefixes_entail_wit_2_2.
Proof.
  left.
  pre_process.
  Exists (sublist (i + 1) (n + 1) (c_string str_l)).
  Exists output_ptrs_2.
  Exists output_rows_2.
  sep_apply_l_atomic
    (CharArray.undef_full_split_to_undef_seg retval (i + 1) (i + 2)).
  1: (split_pures; dump_pre_spatial; lia).
  sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 (i + 1)).
  replace (retval + 0 * sizeof(CHAR)) with retval by lia.
  replace (i + 1 - 0) with (i + 1) by lia.
  rewrite PreH8.
  replace (string_length str_l + 1) with (n + 1) by lia.
  rewrite (CharArray.full_split_to_full str_pre (i + 1) (n + 1) (c_string str_l))
    by lia.
  assert (Hhead :
            sublist 0 (i + 1) (c_string str_l) = prefix_row_payload_14 str_l i).
  {
    unfold prefix_row_payload_14, c_string in *.
    apply sublist_split_app_l.
    - lia.
    - unfold string_length in PreH8.
      lia.
  }
  rewrite Hhead.
  replace (n + 1 - (i + 1)) with (n - i) by lia.
  rewrite PreH8.
  replace (string_length str_l - i) with (n - i) by lia.
  split_pure_spatial.
  - cancel; try lia; try reflexivity.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold c_string, string_length in *.
      rewrite Zlength_sublist.
      2: {
        assert (Hlen : Zlength str_l = n).
        {
          unfold string_length in PreH8.
          lia.
        }
        rewrite Zlength_app.
        change (Zlength (0 :: nil)) with 1.
        rewrite Hlen.
        lia.
      }
      assert (Hlen : Zlength str_l = n).
      {
        unfold string_length in PreH8.
        lia.
      }
      rewrite Hlen.
      lia.
    + unfold prefix_row_payload_14.
      unfold prefix_row_payload_14 in Hhead.
      rewrite <- Hhead.
      assert (Hc_len : n + 1 = Zlength (c_string str_l)).
      {
        unfold c_string.
        rewrite Zlength_app.
        change (Zlength (0 :: nil)) with 1.
        assert (Hlen : Zlength str_l = n).
        {
          unfold string_length in PreH8.
          lia.
        }
        rewrite Hlen.
        lia.
      }
      rewrite <- (sublist_self (c_string str_l) (n + 1)) at 1 by exact Hc_len.
      rewrite (sublist_split 0 (n + 1) (i + 1) (c_string str_l)) by lia.
      rewrite PreH8.
      reflexivity.
    + unfold valid_string, all_ascii in PreH4 |- *.
      destruct PreH4 as [Hascii _].
      unfold prefix_row_payload_14.
      intros j Hj.
      assert (Hbound : 0 <= i + 1 /\ i + 1 <= Zlength str_l).
      {
        unfold string_length in PreH8.
        lia.
      }
      assert (Hj' : 0 <= j < i + 1).
      {
        rewrite Zlength_sublist0 in Hj by exact Hbound.
        exact Hj.
      }
      rewrite Znth_sublist0 by exact Hj'.
      apply Hascii.
      lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Proof.
  left.
  pre_process.
  Exists suffix_2.
  Exists output_ptrs_2.
  Exists output_rows_2.
  replace (i + 1 + 1) with (i + 2) by lia.
  rewrite (CharArray.undef_seg_empty cur (i + 2)).
  split_pure_spatial.
  - unfold prefix_row_14.
    unfold c_string.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i n).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
    cancel (CharArray.full cur (i + 2)
      (prefix_row_payload_14 str_l i ++ 0 :: nil)).
    cancel (CharArray.full str_pre (i + 1) (prefix_row_payload_14 str_l i)).
    cancel (CharArray.full (str_pre + (i + 1) * sizeof(CHAR)) (n - i) suffix_2).
  - entailer!.
Qed.

Lemma proof_of_all_prefixes_entail_wit_5 : all_prefixes_entail_wit_5.
Proof.
  left.
  pre_process.
  Exists (app output_rows_2 (prefix_row_14 str_l i :: nil)).
  Exists (app output_ptrs_2 (cur :: nil)).
  assert (Hheap_append :
            forall ps rs,
              Zlength ps = Zlength rs ->
              prefix_rows_heap_14 ps rs **
              CharArray.full cur (i + 2) (prefix_row_14 str_l i)
              |--
              prefix_rows_heap_14 (ps ++ cur :: nil)
                                  (rs ++ prefix_row_14 str_l i :: nil)).
  {
    intros ps.
    induction ps as [| p ps IH]; intros rs Hlen.
    - destruct rs as [| r rs].
      + simpl.
        cancel (CharArray.full cur (i + 2) (prefix_row_14 str_l i)).
      + simpl in Hlen.
        rewrite Zlength_cons in Hlen.
        lia.
    - destruct rs as [| r rs].
      + simpl in Hlen.
        rewrite Zlength_cons in Hlen.
        lia.
      + simpl in Hlen.
        rewrite !Zlength_cons in Hlen.
        simpl.
        cancel (CharArray.full p (Zlength r) r).
        apply IH.
        lia.
  }
  split_pure_spatial.
  - unfold store_string.
    rewrite PreH20.
    replace (string_length str_l + 1) with (n + 1) by lia.
    sep_apply_l_atomic
      (CharArray.full_merge_to_full str_pre (i + 1) (n + 1)
                                    (prefix_row_payload_14 str_l i) suffix).
    1: lia.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n).
    cancel (PtrArray.seg data 0 (i + 1) (app output_ptrs_2 (cur :: nil))).
    cancel (PtrArray.undef_seg data (i + 1) n).
    apply Hheap_append.
    exact PreH17.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite app_Znth2 by (rewrite PreH17; lia).
      rewrite PreH17.
      replace (i - i) with 0 by lia.
      simpl.
      reflexivity.
    + rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      rewrite PreH16.
      lia.
    + rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      rewrite PreH17.
      lia.
    + unfold prefix_rows_state_14 in PreH18.
      destruct PreH18 as [Hrange Hrows].
      split.
      * rewrite PreH8.
        lia.
      * subst output_rows_2.
        unfold prefix_rows_14.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl prefix_payloads_nat_14.
        rewrite map_app.
        simpl.
        f_equal.
        unfold prefix_row_14, prefix_row_payload_14, sublist.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        reflexivity.
Qed.

Lemma proof_of_all_prefixes_entail_wit_6 : all_prefixes_entail_wit_6.
Proof.
  pre_process.
  rewrite <- derivable1_orp_intros1.
  Exists output_rows_2.
  Exists output_ptrs_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n).
    cancel (store_string str_pre str_l).
    cancel (PtrArray.seg data 0 (i + 1) output_ptrs_2).
    cancel (PtrArray.undef_seg data (i + 1) n).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
  - entailer!.
    replace (i + 1 - 1) with i by lia.
    exact PreH12.
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof. Admitted. 

Lemma proof_of_all_prefixes_return_wit_2 : all_prefixes_return_wit_2.
Proof. Admitted. 

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  right.
  pre_process.
  entailer!.
  rewrite PreH4.
  apply string_length_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_6_pure_split_goal_1 : all_prefixes_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_6_pure_split_goal_2 : all_prefixes_partial_solve_wit_6_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_all_prefixes_partial_solve_wit_6_pure : all_prefixes_partial_solve_wit_6_pure.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - entailer!.
    unfold prefix_rows_state_14 in PreH21.
    destruct PreH21 as [_ Hrows].
    subst output_rows.
    assert (Hprefix_len :
              Zlength (prefix_row_payload_14 str_l i) = i + 1).
    {
      unfold prefix_row_payload_14.
      assert (Hbound : 0 <= i + 1 /\ i + 1 <= Zlength str_l).
      {
        unfold string_length in *.
        lia.
      }
      rewrite Zlength_sublist0 by exact Hbound.
      lia.
    }
    rewrite PreH19.
    exact Hprefix_len.
  - entailer!.
    assert (Hprefix_len :
              Zlength (prefix_row_payload_14 str_l i) = i + 1).
    {
      unfold prefix_row_payload_14.
      assert (Hbound : 0 <= i + 1 /\ i + 1 <= Zlength str_l).
      {
        unfold string_length in *.
        lia.
      }
      rewrite Zlength_sublist0 by exact Hbound.
      lia.
    }
    exact Hprefix_len.
Qed.
