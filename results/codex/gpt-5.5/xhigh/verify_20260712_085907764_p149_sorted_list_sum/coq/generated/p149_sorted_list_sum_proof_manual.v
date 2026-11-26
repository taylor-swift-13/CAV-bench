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
From SimpleC.EE.CAV.verify_20260712_085907764_p149_sorted_list_sum Require Import p149_sorted_list_sum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p149_sorted_list_sum.
Local Open Scope sac.

Lemma proof_of_sorted_list_sum_entail_wit_1 : sorted_list_sum_entail_wit_1.
Proof.
  pre_process_default.
  Exists (@nil Z). Exists (@nil (list Z)).
  rewrite PtrArray.seg_empty.
  unfold filter_even_state_149, filter_even_prefix_149, filter_even_rows_149.
  simpl.
  pose proof (Zlength_nonneg rows).
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_2 : sorted_list_sum_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst_pre i lst_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    set (payload := row_payload_z_149 (Znth i rows nil)) in *.
    Exists row_ptr. Exists output_ptrs_2. Exists output_rows_2.
    pose proof PreH10 as Hwf_all.
    destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
    destruct (Hwf i ltac:(lia)) as [Hrow [Hvalid Hlen]].
    change (row_payload_z_149 (Znth i rows nil)) with payload in Hrow.
    change (row_payload_z_149 (Znth i rows nil)) with payload in Hvalid.
    change (row_payload_z_149 (Znth i rows nil)) with payload in Hlen.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil)).
    assert (Hstore:
      CharArray.full row_ptr (Zlength (Znth i rows nil))
        (Znth i rows nil) |-- store_string row_ptr payload).
    {
      unfold store_string, string_length.
      rewrite Hrow.
      unfold c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      replace (Zlength payload + (1 + 0)) with (Zlength payload + 1) by lia.
      entailer!.
    }
    sep_apply_l_atomic Hstore.
    subst payload.
    entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_4 : sorted_list_sum_entail_wit_4.
Proof.
  pre_process_default.
  pose proof PreH12 as Hwf_all.
  destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
  assert (Hretval_nonneg: 0 <= retval).
  { rewrite PreH2. unfold string_length. apply Zlength_nonneg. }
  assert (Heven: even_row_z_149 (Znth i rows nil) = true).
  { unfold even_row_z_149, row_len_z_149.
    rewrite <- PreH2.
    rewrite Zeven_mod.
    replace (retval mod 2) with (Z.rem retval 2).
    - rewrite PreH1. reflexivity.
    - apply Z.rem_mod_nonneg; lia. }
  pose proof PreH14 as Hstate_i.
  destruct PreH14 as [Hirows Houtrows].
  assert (Hfirst:
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ (Znth i rows nil :: nil)).
  { pose proof (sublist_split 0 (i + 1) i rows ltac:(lia) ltac:(lia)) as Hsplit.
    rewrite (sublist_single nil i rows) in Hsplit by lia.
    unfold sublist in Hsplit.
    simpl in Hsplit.
    exact Hsplit. }
  assert (Hfilter_app: forall l,
    filter_even_rows_149 (l ++ (Znth i rows nil :: nil)) =
    filter_even_rows_149 l ++ (Znth i rows nil :: nil)).
  { intros l. induction l as [|a rest IH]; simpl.
    - rewrite Heven. reflexivity.
    - destruct (even_row_z_149 a); simpl; rewrite IH; reflexivity. }
  assert (Htake: filter_even_step_take_149 rows i output_rows_2
    (output_rows_2 ++ (Znth i rows nil :: nil))).
  { unfold filter_even_step_take_149.
    split; [reflexivity|].
    unfold filter_even_state_149, filter_even_prefix_149 in *.
    split; [lia|].
    rewrite Houtrows.
    rewrite Hfirst.
    rewrite Hfilter_app.
    reflexivity. }
  assert (Hstore:
    CharArray.full cur
      (string_length (row_payload_z_149 (Znth i rows nil)) + 1)
      (c_string (row_payload_z_149 (Znth i rows nil))) |--
    store_string cur (row_payload_z_149 (Znth i rows nil))).
  { unfold store_string, string_length.
    entailer!. }
  Exists output_ptrs_2.
  Exists (output_ptrs_2 ++ (cur :: nil)).
  Exists output_rows_2.
  Exists (output_rows_2 ++ (Znth i rows nil :: nil)).
  sep_apply_l_atomic Hstore.
  entailer!.
  all: try solve [
    exact (proj2 Htake) |
    exact Hstate_i |
    rewrite Zlength_app, Zlength_cons, Zlength_nil; lia ].
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_5 : sorted_list_sum_entail_wit_5.
Proof.
  pre_process_default.
  pose proof PreH12 as Hwf_all.
  destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
  assert (Hretval_nonneg: 0 <= retval).
  { rewrite PreH2. unfold string_length. apply Zlength_nonneg. }
  assert (Heven: even_row_z_149 (Znth i rows nil) = false).
  { unfold even_row_z_149, row_len_z_149.
    rewrite <- PreH2.
    rewrite Zeven_mod.
    destruct (retval mod 2) eqn:Hmod; try reflexivity.
    exfalso. apply PreH1.
    rewrite (Z.rem_mod_nonneg retval 2) by lia.
    exact Hmod. }
  pose proof PreH14 as Hstate_i.
  destruct PreH14 as [Hirows Houtrows].
  assert (Hfirst:
    firstn (Z.to_nat (i + 1)) rows =
    firstn (Z.to_nat i) rows ++ (Znth i rows nil :: nil)).
  { pose proof (sublist_split 0 (i + 1) i rows ltac:(lia) ltac:(lia)) as Hsplit.
    rewrite (sublist_single nil i rows) in Hsplit by lia.
    unfold sublist in Hsplit.
    simpl in Hsplit.
    exact Hsplit. }
  assert (Hfilter_skip: forall l,
    filter_even_rows_149 (l ++ (Znth i rows nil :: nil)) =
    filter_even_rows_149 l).
  { intros l. induction l as [|a rest IH]; simpl.
    - rewrite Heven. reflexivity.
    - destruct (even_row_z_149 a); simpl; rewrite IH; reflexivity. }
  assert (Hkeep: filter_even_step_keep_149 rows i output_rows_2).
  { unfold filter_even_step_keep_149.
    unfold filter_even_state_149, filter_even_prefix_149 in *.
    split; [lia|].
    rewrite Houtrows.
    rewrite Hfirst.
    rewrite Hfilter_skip.
    reflexivity. }
  Exists output_ptrs_2. Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_6_1 : sorted_list_sum_entail_wit_6_1.
Proof.
  pre_process_default.
  pose proof PreH10 as Hwf_all.
  destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
  set (payload := row_payload_z_149 (Znth i rows nil)) in *.
  destruct (Hwf i ltac:(lia)) as [Hrow [Hvalid Hlen]].
  change (row_payload_z_149 (Znth i rows nil)) with payload in Hrow.
  assert (Hcstrlen: Zlength (c_string payload) = string_length payload + 1).
  { unfold string_length, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  Exists output_ptrs_2. Exists output_rows_2.
  unfold store_string.
  rewrite <- Hcstrlen.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre cur rows (c_string payload)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full cur
    (Zlength (c_string payload)) (c_string payload)) with
    (CharArray.full cur (Zlength (c_string payload))
      (c_string payload)) in Hmerge.
  assert (Hreplace: replace_Znth i (c_string payload) rows = rows).
  { rewrite <- Hrow. apply replace_Znth_Znth. }
  rewrite Hreplace in Hmerge.
  rewrite sizeof_ptr.
  entailer!.
  sep_apply_l_atomic Hmerge.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_6_2 : sorted_list_sum_entail_wit_6_2.
Proof.
  pre_process_default.
  pose proof PreH12 as Hwf_all.
  destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
  set (payload := row_payload_z_149 (Znth i rows nil)) in *.
  destruct (Hwf i ltac:(lia)) as [Hrow [Hvalid Hlen]].
  change (row_payload_z_149 (Znth i rows nil)) with payload in Hrow.
  assert (Hcstrlen: Zlength (c_string payload) = string_length payload + 1).
  { unfold string_length, c_string.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  Exists output_ptrs_next. Exists output_rows_next.
  unfold store_string.
  rewrite <- Hcstrlen.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst_pre i lst_size_pre cur rows (c_string payload)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full cur
    (Zlength (c_string payload)) (c_string payload)) with
    (CharArray.full cur (Zlength (c_string payload))
      (c_string payload)) in Hmerge.
  assert (Hreplace: replace_Znth i (c_string payload) rows = rows).
  { rewrite <- Hrow. apply replace_Znth_Znth. }
  rewrite Hreplace in Hmerge.
  rewrite sizeof_ptr.
  entailer!.
  sep_apply_l_atomic Hmerge.
  - entailer!.
  - entailer!.
Qed.

Lemma proof_of_sorted_list_sum_entail_wit_8 : sorted_list_sum_entail_wit_8.
Proof.
  pre_process_default.
  assert (Hi: i = lst_size_pre) by lia.
  pose proof PreH14 as Hwf_all.
  destruct Hwf_all as [Hrowslen [Hnmax Hwf]].
  assert (Hfilter_end: filter_even_state_149 rows (Zlength rows) output_rows_2).
  { rewrite Hrowslen. rewrite <- Hi. exact PreH16. }
  assert (Hfilter_done: filter_even_state_149 rows lst_size_pre output_rows_2).
  { rewrite <- Hrowslen. exact Hfilter_end. }
  assert (Hstring_len_even: forall l,
    Nat.even (String.length (string_of_list_z_149 l)) = Z.even (Zlength l)).
  { induction l as [|a rest IH].
    - reflexivity.
    - cbn [string_of_list_z_149].
      change (String.length (String (ascii_of_z_149 a) (string_of_list_z_149 rest)))
        with (S (String.length (string_of_list_z_149 rest))).
      rewrite Nat.even_succ.
      rewrite <- Nat.negb_even.
      rewrite IH.
      rewrite Zlength_cons.
      rewrite Z.even_succ.
      rewrite Zodd_even_bool.
      reflexivity. }
  assert (Heven_row: forall row,
    has_even_length (row_string_z_149 row) = even_row_z_149 row).
  { intro row.
    unfold has_even_length, row_string_z_149, even_row_z_149,
      row_len_z_149, string_length.
    apply Hstring_len_even. }
  assert (Hfilter_map_all: forall rs,
    rows_to_strings_z_149 (filter_even_rows_149 rs) =
    filter has_even_length (rows_to_strings_z_149 rs)).
  { induction rs as [|row rest IH].
    - reflexivity.
    - simpl filter_even_rows_149.
      unfold rows_to_strings_z_149 in *.
      simpl in *.
      rewrite <- IH.
      rewrite Heven_row.
      destruct (even_row_z_149 row); reflexivity. }
  assert (Hfirst_all: firstn (Z.to_nat (Zlength rows)) rows = rows).
  { replace (Z.to_nat (Zlength rows)) with (length rows).
    - apply firstn_all.
    - rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity. }
  assert (Hfilter_strings:
    rows_to_strings_z_149 output_rows_2 =
    filter has_even_length (rows_to_strings_z_149 rows)).
  { destruct Hfilter_end as [_ Hout].
    rewrite Hout.
    unfold filter_even_prefix_149.
    rewrite Hfirst_all.
    apply Hfilter_map_all. }
  assert (Hperm_map:
    Permutation (rows_to_strings_z_149 output_rows_2)
      (rows_to_strings_z_149 sorted_rows_2)).
  { unfold rows_to_strings_z_149. apply Permutation_map. exact PreH4. }
  assert (Hspec: problem_149_spec_z rows sorted_rows_2).
  { unfold problem_149_spec_z, problem_149_spec.
    split.
    - rewrite <- Hfilter_strings.
      apply Permutation_sym.
      exact Hperm_map.
    - unfold string_rows_sorted in PreH3.
      exact PreH3. }
  Exists sorted_ptrs_2. Exists sorted_rows_2. Exists output_ptrs_2. Exists output_rows_2.
  unfold rows_length, ptrs_length in *.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_return_wit_1 : sorted_list_sum_return_wit_1.
Proof.
  pre_process_default.
  Exists sorted_ptrs. Exists sorted_rows. Exists output_size_2. Exists data_2.
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_3_pure : sorted_list_sum_partial_solve_wit_3_pure.
Proof.
  pre_process_default.
  destruct PreH9 as [Hrowslen _].
  entailer!.
Qed.

Lemma proof_of_sorted_list_sum_partial_solve_wit_5_pure : sorted_list_sum_partial_solve_wit_5_pure.
Proof.
  pre_process_default.
  destruct PreH10 as [_ [Hnmax _]].
  unfold rows_length, ptrs_length in *.
  entailer!.
Qed.
