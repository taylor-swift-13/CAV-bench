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
From SimpleC.EE.CAV.verify_20260630_1725041672_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260630_1725041672_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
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
  left; pre_process.
  Exists (@nil (@list Z)) (@nil Z).
  unfold prefix_rows_heap_14, prefix_rows_state_14, prefix_rows_14,
    prefix_payloads_nat_14, string_length.
  simpl.
  sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 retval).
  rewrite (PtrArray.seg_empty retval_3 0 0).
  entailer!.
  - unfold naive_C_Rules.string_length; apply Zlength_nonneg.
  - rewrite PreH3; unfold string_length; apply Zlength_nonneg.
Qed. 

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  left; pre_process.
  Exists (sublist (i + 1) (string_length str_l + 1) (c_string str_l))
    output_rows_2 output_ptrs_2.
  unfold prefix_row_payload_14.
  sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg retval (i + 1) (i + 2)).
  { entailer!. }
  sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 (i + 1)).
  replace (retval + 0 * sizeof(CHAR)) with retval by lia.
  replace (i + 1 - 0) with (i + 1) by lia.
  sep_apply_l_atomic (CharArray.full_split_to_seg str (i + 1) (string_length str_l + 1)
    (c_string str_l)).
  { entailer!. }
  replace (sublist 0 (i + 1) (c_string str_l)) with (sublist 0 (i + 1) str_l).
  2:{
    unfold c_string, string_lib.string_length in *.
    rewrite sublist_split_app_l by lia.
    reflexivity.
  }
  sep_apply_l_atomic (CharArray.seg_to_full str 0 (i + 1) (sublist 0 (i + 1) str_l)).
  replace (str + 0 * sizeof(CHAR)) with str by lia.
  replace (i + 1 - 0) with (i + 1) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + symmetry.
      replace (sublist 0 (i + 1) str_l)
        with (sublist 0 (i + 1) (c_string str_l)).
      2:{
        unfold c_string, string_lib.string_length in *.
        rewrite sublist_split_app_l by lia.
        reflexivity.
      }
      rewrite <- (sublist_split 0 (string_length str_l + 1) (i + 1)
        (c_string str_l)) by (
        unfold c_string, string_length, string_lib.string_length in *;
        try rewrite Zlength_app; try change (Zlength (0 :: nil)) with 1; lia).
      unfold c_string, string_length, string_lib.string_length in *.
      rewrite sublist_self by
        (rewrite Zlength_app; change (Zlength (0 :: nil)) with 1; reflexivity).
      reflexivity.
    + unfold string_length, string_lib.string_length in *.
      rewrite Zlength_sublist by (rewrite <- PreH4; lia).
      lia.
    + unfold all_ascii, string_length, string_lib.string_length in *.
      intros k Hk.
      destruct PreH9 as [Hascii _].
      rewrite Znth_sublist by
        (rewrite Zlength_sublist in Hk by (rewrite <- PreH4; lia); lia).
      apply Hascii.
      rewrite Zlength_sublist in Hk by (rewrite <- PreH4; lia).
      lia.
Qed. 

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof.
  left; pre_process.
  Exists src_tail_2 output_rows_2 output_ptrs_2.
  unfold prefix_row_14.
  unfold naive_C_Rules.c_string.
  replace ((i + 1) + 1) with (i + 2) by lia.
  rewrite CharArray.undef_seg_empty.
  sep_apply_l_atomic (PtrArray.undef_seg_split_to_undef_missing_i data i i n).
  try rewrite sizeof_ptr.
  entailer!.
  try rewrite sizeof_ptr.
  split_pure_spatial; try solve [cancel | entailer!].
Qed. 

Lemma proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Proof.
  left; pre_process.
  Exists src_tail_2 output_rows_2 output_ptrs_2.
  rewrite sizeof_ptr.
  sep_apply_l_atomic (PtrArray.seg_single data i cur_addr_v).
  sep_apply_l_atomic (PtrArray.seg_merge_to_seg data 0 i (i + 1)
    output_ptrs_2 (cur_addr_v :: nil)).
  { entailer!. }
  sep_apply_l_atomic (PtrArray.undef_missing_i_to_undef_seg_head data i n).
  { entailer!. }
  sep_apply_l_atomic (CharArray.full_to_seg str (i + 1) (prefix_row_payload_14 str_l i)).
  sep_apply_l_atomic (CharArray.seg_merge_to_full str 0 (i + 1)
    (string_length str_l + 1) (prefix_row_payload_14 str_l i) src_tail_2).
  { entailer!. }
  assert (Hheap_app: forall ps rs p row,
    Zlength ps = Zlength rs ->
    prefix_rows_heap_14 ps rs ** CharArray.full p (Zlength row) row
    |-- prefix_rows_heap_14 (ps ++ p :: nil) (rs ++ row :: nil)).
  {
    induction ps as [|p0 ps IH]; intros rs p row Hlen.
    - destruct rs as [|r rs].
      + simpl.
        rewrite sepcon_emp_logic_equiv'.
        rewrite <- logic_equiv_sepcon_emp.
        entailer!.
      + exfalso.
        pose proof (@Zlength_nonneg (list Z) rs).
        pose proof (@Zlength_nil Z).
        pose proof (@Zlength_cons (list Z) r rs).
        lia.
    - destruct rs as [|r rs].
      + exfalso.
        pose proof (@Zlength_nonneg Z ps).
        pose proof (@Zlength_nil (list Z)).
        pose proof (@Zlength_cons Z p0 ps).
        lia.
      + 
      simpl in Hlen.
      simpl prefix_rows_heap_14.
      assert (Htail_len: Zlength ps = Zlength rs).
      {
        pose proof (@Zlength_cons Z p0 ps).
        pose proof (@Zlength_cons (list Z) r rs).
        lia.
      }
      sep_apply_l_atomic (IH rs p row).
      { entailer!. }
      cancel.
  }
  assert (Hpayload_len: forall s k,
    Zlength (prefix_payloads_nat_14 s k) = Z.of_nat k).
  {
    intros s k; induction k; simpl.
    - reflexivity.
    - rewrite Zlength_app, IHk.
      replace (Zlength (firstn (S k) s :: nil)) with 1.
      2:{
        pose proof (@Zlength_cons (list Z) (firstn (S k) s) nil).
        pose proof (@Zlength_nil (list Z)).
        lia.
      }
      change (Z.pos (Pos.of_succ_nat k)) with (Z.of_nat (S k)).
      rewrite Nat2Z.inj_succ.
      lia.
  }
  assert (Hrows_len: Zlength output_ptrs_2 = Zlength output_rows_2).
  {
    unfold prefix_rows_state_14 in PreH11.
    destruct PreH11 as [_ Hrows].
    subst output_rows_2.
    unfold prefix_rows_14.
    rewrite Zlength_map, Hpayload_len.
    rewrite Z2Nat.id by lia.
    exact PreH10.
  }
  sep_apply_l_atomic (Hheap_app output_ptrs_2 output_rows_2 cur_addr_v
    (prefix_row_14 str_l i)).
  { exact Hrows_len. }
  replace (str + 0 * sizeof (CHAR)) with str by lia.
  replace (string_length str_l + 1 - 0) with (string_length str_l + 1) by lia.
  rewrite <- PreH12.
  entailer!.
Qed. 

Lemma proof_of_all_prefixes_entail_wit_5 : all_prefixes_entail_wit_5.
Proof.
  left; pre_process.
  Exists (output_rows_2 ++ prefix_row_14 str_l i :: nil)
    (output_ptrs_2 ++ cur_addr_v :: nil).
  entailer!.
  - rewrite Zlength_app, PreH10. simpl. lia.
  - unfold prefix_rows_state_14 in *.
    destruct PreH11 as [Hrange Hrows].
    split; [lia|].
    subst output_rows_2.
    unfold prefix_rows_14, prefix_payloads_nat_14, prefix_row_14.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    f_equal.
    rewrite firstn_Zfirstn.
    unfold prefix_row_payload_14.
    rewrite Z2Nat.id by lia.
    reflexivity.
Qed. 

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  left; pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  unfold store_string.
  entailer!.
  - unfold prefix_rows_state_14 in PreH12.
    destruct PreH12 as [[_ Hle] Hrows].
    rewrite PreH2 in PreH1.
    assert (i = string_length str_l) by lia.
    subst i.
    subst output_rows_2.
    unfold prefix_rows_14.
    rewrite map_length, Zlength_correct.
    rewrite Nat2Z.inj_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  - rewrite PreH11, PreH2.
    assert (i = string_length str_l) by lia.
    subst i; reflexivity.
  - unfold problem_14_spec_z.
    unfold prefix_rows_state_14 in PreH12.
    destruct PreH12 as [[_ Hle] Hrows].
    rewrite PreH2 in PreH1.
    assert (i = string_length str_l) by lia.
    subst i.
    subst output_rows_2.
    unfold prefix_rows_14, rows_to_strings_z_14.
    unfold problem_14_pre_z in PreH10.
    exact PreH10.
  - rewrite PreH2.
    assert (i = string_length str_l) by lia.
    subst i.
    cancel (PtrArray.seg data_2 0 (string_length str_l) output_ptrs_2).
Qed. 

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite PreH4.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof.
  right.
  apply proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Qed. 
