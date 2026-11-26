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
From SimpleC.EE.CAV.verify_20260629_02242110090_p028_concatenate Require Import p028_concatenate_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28.
  simpl.
  destruct PreH3 as [Hrows _].
  rewrite Hrows.
  lia.
Qed.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr (row_payload_z_28 (Znth i rows nil)).
    split_pure_spatial.
    + rewrite sizeof_ptr.
      change (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
        with (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
      cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
      cancel (StorePtrAsElement.storeA strings_pre i row_ptr).
      cancel (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
        try (destruct PreH12 as [_ Hwf];
             destruct (Hwf i ltac:(lia)) as [Hrow [Hvalid [Hascii Hlen]]];
             first [exact Hrow | exact Hvalid | exact Hascii | exact Hlen]);
        unfold row_len_z_28, string_length; reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_3 : concatenate_entail_wit_3.
Proof.
  pre_process_default.
  Exists row_payload_2.
  rewrite <- PreH14.
  unfold store_string.
  split_pure_spatial.
  - rewrite PreH15.
    rewrite c_string_Zlength.
    unfold naive_C_Rules.string_length, string_length.
    cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel ((strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr (Zlength row_payload_2 + 1) (c_string row_payload_2)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof.
  pre_process_default.
  assert (Hrowlen_ret: retval = string_length row_payload_2).
  {
    rewrite PreH1.
    rewrite <- PreH16.
    reflexivity.
  }
  assert (Hprefix_succ:
    concat_prefix_len_28 rows (i + 1) =
    concat_prefix_len_28 rows i + string_length row_payload_2).
  {
    unfold concat_prefix_len_28, concat_prefix_payload_28.
    assert (Hfirst_nat: forall (A: Type) (n: nat) (l: list A) (d: A),
      (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
    {
      intros A n.
      induction n as [|n IH]; intros l d Hlt; destruct l as [|a l]; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IH. lia.
    }
    assert (Hconcat_app: forall l1 l2,
      concat_rows_payload_28 (l1 ++ l2) =
      concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2).
    {
      induction l1 as [|r rs IH]; intros l2; simpl.
      - reflexivity.
      - rewrite IH. rewrite app_assoc. reflexivity.
    }
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite Hfirst_nat with (d := @nil Z).
    2:{
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      destruct PreH13 as [Hrows _]. rewrite Hrows. lia.
    }
    rewrite Hconcat_app. simpl.
    change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
    rewrite <- PreH16.
    rewrite app_nil_r.
    rewrite Zlength_app.
    unfold string_length.
    lia.
  }
  assert (Htotal_next: total + retval = 1 + concat_prefix_len_28 rows (i + 1)).
  {
    destruct PreH10 as [_ Htotal].
    rewrite Htotal.
    rewrite Hrowlen_ret.
    rewrite Hprefix_succ.
    lia.
  }
  assert (Hnext_bound: total + retval < INT_MAX).
  {
    rewrite Htotal_next.
    replace (1 + concat_prefix_len_28 rows (i + 1))
      with (concat_prefix_len_28 rows (i + 1) + 1) by lia.
    apply PreH14.
    destruct PreH13 as [Hrows _]. lia.
  }
  assert (Hretval_nonneg: 0 <= retval).
  {
    rewrite Hrowlen_ret.
    rewrite <- PreH22.
    apply Zlength_nonneg.
  }
  assert (Htotal_ret_pos: 0 < total + retval) by lia.
  Exists row_payload_2.
  rewrite <- PreH16.
  split_pure_spatial.
  - cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel ((strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (store_string row_ptr row_payload_2).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
  pre_process_default.
  assert (Hnext_state: total_prefix_state_28 rows (i + 1) (total + len0)).
  {
    unfold total_prefix_state_28. split.
    - destruct PreH13 as [Hrows _]. lia.
    - exact PreH10.
  }
  replace (row_payload_z_28 (Znth i rows nil)) with row_payload by exact PreH16.
  unfold store_string.
  rewrite <- c_string_Zlength.
  rewrite <- PreH17.
  replace (Zlength (naive_C_Rules.c_string row_payload))
    with (Zlength (Znth i rows nil)) by (rewrite PreH17; reflexivity).
  rewrite sizeof_ptr.
  change (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  split_pure_spatial.
  - replace (CharPtrArray2.full strings_pre strings_size_pre rows) with
      (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows nil) rows))
      by (rewrite replace_Znth_Znth; reflexivity).
    sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
    + entailer!.
    + cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
      cancel ((strings_pre + i * 4) # Ptr |-> row_ptr).
      cancel (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Proof.
  pre_process_default.
  assert (i = strings_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_9 : concatenate_entail_wit_9.
Proof.
  pre_process_default.
  assert (Hsize_nonneg: 0 <= strings_size_pre).
  { destruct PreH6 as [[Hlo _] _]. exact Hlo. }
  assert (Hprefix0: concat_prefix_payload_28 rows 0 = nil).
  { unfold concat_prefix_payload_28. simpl. reflexivity. }
  assert (Hprefixlen0: concat_prefix_len_28 rows 0 = 0).
  { unfold concat_prefix_len_28. rewrite Hprefix0. reflexivity. }
  assert (Hcopy0: copy_prefix_state_28 rows 0 k (@nil Z)).
  {
    unfold copy_prefix_state_28. subst k. rewrite Hprefix0. simpl.
    split; [|split]; try reflexivity.
    destruct PreH6 as [[_ Hhi] _]. lia.
  }
  Exists (@nil Z).
  subst k len.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_split_to_undef_seg out 0 total).
    + entailer!.
    + sep_apply_l_atomic (strncpy_undef_seg_empty_to_full_nil out).
      cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
      cancel (CharArray.full out 0 nil).
      cancel (CharArray.undef_seg out 0 total).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_10 : concatenate_entail_wit_10.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr (row_payload_z_28 (Znth i rows nil)) out_l_2.
    split_pure_spatial.
    + rewrite sizeof_ptr.
      change (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
        with (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
      cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
      cancel (StorePtrAsElement.storeA strings_pre i row_ptr).
      cancel (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
      cancel (CharArray.full out k out_l_2).
      cancel (CharArray.undef_seg out k total).
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
        try (destruct PreH17 as [_ Hwf];
             destruct (Hwf i ltac:(lia)) as [Hrow [Hvalid [Hascii Hlen]]];
             first [exact Hrow | exact Hvalid | exact Hascii | exact Hlen]);
        unfold row_len_z_28, string_length; reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_11 : concatenate_entail_wit_11.
Proof.
  pre_process_default.
  Exists row_payload_2 out_l_2.
  rewrite <- PreH19.
  unfold store_string.
  split_pure_spatial.
  - rewrite PreH20.
    rewrite c_string_Zlength.
    unfold naive_C_Rules.string_length, string_length.
    cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel ((strings_pre + i * sizeof(PTR)) # Ptr |-> row_ptr).
    cancel (CharArray.full row_ptr (Zlength row_payload_2 + 1) (c_string row_payload_2)).
    cancel (CharArray.full out k out_l_2).
    cancel (CharArray.undef_seg out k total).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_12 : concatenate_entail_wit_12.
Proof.
  unfold concatenate_entail_wit_12.
  right.
  pre_process_default.
  assert (Hretval_rowlen: retval = row_len_z_28 (Znth i rows nil)).
  {
    rewrite PreH1.
    rewrite <- PreH21.
    rewrite <- PreH25.
    reflexivity.
  }
  assert (Hretval_zlen: retval = Zlength (row_payload_z_28 (Znth i rows nil))).
  {
    rewrite PreH1.
    rewrite <- PreH21.
    rewrite <- PreH27.
    reflexivity.
  }
  assert (Hretval_nonneg: 0 <= retval).
  {
    rewrite Hretval_zlen.
    apply Zlength_nonneg.
  }
  assert (Hprefix_succ:
    concat_prefix_len_28 rows (i + 1) =
    concat_prefix_len_28 rows i + string_length row_payload_2).
  {
    unfold concat_prefix_len_28, concat_prefix_payload_28.
    assert (Hfirst_nat: forall (A: Type) (n: nat) (l: list A) (d: A),
      (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
    {
      intros A n.
      induction n as [|n IH]; intros l d Hlt; destruct l as [|a l]; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IH. lia.
    }
    assert (Hconcat_app: forall l1 l2,
      concat_rows_payload_28 (l1 ++ l2) =
      concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2).
    {
      induction l1 as [|r rs IH]; intros l2; simpl.
      - reflexivity.
      - rewrite IH. rewrite app_assoc. reflexivity.
    }
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite Hfirst_nat with (d := @nil Z).
    2:{
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      destruct PreH18 as [Hrows _]. rewrite Hrows. lia.
    }
    rewrite Hconcat_app. simpl.
    change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
    rewrite <- PreH21.
    rewrite app_nil_r.
    rewrite Zlength_app.
    unfold string_length.
    lia.
  }
  assert (Hkretval_prefix:
    k + retval = concat_prefix_len_28 rows (i + 1)).
  {
    rewrite PreH13.
    rewrite PreH1.
    rewrite <- PreH21.
    rewrite Hprefix_succ.
    lia.
  }
  assert (Hprefix_le_total:
    concat_prefix_len_28 rows (i + 1) <=
    concat_prefix_len_28 rows strings_size_pre).
  {
    unfold concat_prefix_len_28, concat_prefix_payload_28.
    assert (Hconcat_app: forall l1 l2,
      concat_rows_payload_28 (l1 ++ l2) =
      concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2).
    {
      induction l1 as [|r rs IH]; intros l2; simpl.
      - reflexivity.
      - rewrite IH. rewrite app_assoc. reflexivity.
    }
    set (n := Z.to_nat (i + 1)).
    set (m := Z.to_nat strings_size_pre).
    assert (Hnle: (n <= m)%nat).
    {
      subst n m.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      lia.
    }
    replace (firstn m rows) with (firstn n rows ++ skipn n (firstn m rows)).
    2:{
      transitivity (firstn n (firstn m rows) ++ skipn n (firstn m rows)).
      - f_equal.
        rewrite firstn_firstn.
        replace (Init.Nat.min n m) with n by lia.
        reflexivity.
      - rewrite firstn_skipn. reflexivity.
    }
    rewrite Hconcat_app.
    rewrite Zlength_app.
    pose proof (Zlength_nonneg (concat_rows_payload_28 (firstn n rows))).
    pose proof (Zlength_nonneg (concat_rows_payload_28 (skipn n (firstn m rows)))).
    lia.
  }
  assert (Hkretval_lt_total: k + retval < total).
  {
    rewrite Hkretval_prefix.
    destruct PreH10 as [_ Htotal].
    rewrite Htotal.
    lia.
  }
  assert (Hkretval_int: k + retval < INT_MAX).
  {
    rewrite Hkretval_prefix.
    pose proof (PreH19 (i + 1) ltac:(lia)).
    lia.
  }
  assert (Hpayload_sub:
    sublist 0 retval (c_string (row_payload_z_28 (Znth i rows nil))) =
    row_payload_z_28 (Znth i rows nil)).
  {
    rewrite Hretval_zlen.
    unfold c_string.
    apply sublist_app_exact1.
  }
  assert (Hterm_sub:
    sublist retval (retval + 1) (c_string (row_payload_z_28 (Znth i rows nil))) =
    0 :: nil).
  {
    rewrite Hretval_zlen.
    unfold c_string.
    apply helper_sublist_app_last_Z.
  }
  rewrite <- PreH1.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.full_split_to_full
      row_ptr retval (retval + 1) (c_string (row_payload_z_28 (Znth i rows nil)))).
    + entailer!.
    + rewrite Hpayload_sub.
      replace (retval + 1 - retval) with 1 by lia.
      rewrite Hterm_sub.
      sep_apply_l_atomic (helper_chararray_full_single_point
        (row_ptr + retval * sizeof(CHAR)) 0).
      sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_seg
        out k (k + retval) total).
      * entailer!.
      * sep_apply_l_atomic (CharArray.undef_seg_to_undef_full
          out k (k + retval)).
        replace (k + retval - k) with retval by lia.
        cancel (CharArray.full row_ptr retval (row_payload_z_28 (Znth i rows nil))).
        cancel ((row_ptr + retval * sizeof(CHAR)) # Char |-> 0).
        cancel (CharArray.undef_full (out + k * sizeof(CHAR)) retval).
        cancel (CharArray.undef_seg out (k + retval) total).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_13 : concatenate_entail_wit_13.
Proof.
  unfold concatenate_entail_wit_13.
  right.
  pre_process_default.
  set (payload := row_payload_z_28 (Znth i rows nil)).
  replace (Zlength (Znth i rows nil)) with (len + 1).
  2:{
    rewrite PreH26.
    rewrite c_string_Zlength.
    unfold naive_C_Rules.string_length.
    rewrite PreH31.
    lia.
  }
  replace (Znth i rows nil) with (payload ++ 0 :: nil).
  2:{
    subst payload.
    transitivity (c_string row_payload_2).
    - rewrite PreH25.
      unfold c_string.
      reflexivity.
    - symmetry. exact PreH26.
  }
  sep_apply_r_atomic (CharArray.full_merge_to_full row_ptr len (len + 1)
    payload (0 :: nil)).
  - entailer!.
  - sep_apply_l_atomic (helper_chararray_point_to_full_single
      (row_ptr + len * sizeof(CHAR)) 0).
    replace (len + 1 - len) with 1 by lia.
    cancel (CharArray.full row_ptr len payload).
    cancel (CharArray.full (row_ptr + len * sizeof(CHAR)) 1 (0 :: nil)).
Qed.

Lemma proof_of_concatenate_entail_wit_14 : concatenate_entail_wit_14.
Proof.
  unfold concatenate_entail_wit_14.
  right.
  pre_process_default.
  assert (Hprefix_payload_succ:
    concat_prefix_payload_28 rows (i + 1) =
    concat_prefix_payload_28 rows i ++ row_payload).
  {
    unfold concat_prefix_payload_28.
    assert (Hfirst_nat: forall (A: Type) (n: nat) (l: list A) (d: A),
      (n < length l)%nat -> firstn (S n) l = firstn n l ++ nth n l d :: nil).
    {
      intros A n.
      induction n as [|n IH]; intros l d Hlt; destruct l as [|a l]; simpl in *; try lia.
      - reflexivity.
      - f_equal. apply IH. lia.
    }
    assert (Hconcat_app: forall l1 l2,
      concat_rows_payload_28 (l1 ++ l2) =
      concat_rows_payload_28 l1 ++ concat_rows_payload_28 l2).
    {
      induction l1 as [|r rs IH]; intros l2; simpl.
      - reflexivity.
      - rewrite IH. rewrite app_assoc. reflexivity.
    }
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite Hfirst_nat with (d := @nil Z).
    2:{
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      destruct PreH22 as [Hrows _]. rewrite Hrows. lia.
    }
    rewrite Hconcat_app. simpl.
    change (nth (Z.to_nat i) rows nil) with (Znth i rows nil).
    rewrite <- PreH25.
    rewrite app_nil_r.
    reflexivity.
  }
  assert (Hout_payload:
    concat_prefix_payload_28 rows (i + 1) = out_l_2 ++ row_payload).
  {
    rewrite Hprefix_payload_succ.
    rewrite <- PreH12.
    reflexivity.
  }
  assert (Hcopy_next:
    copy_prefix_state_28 rows (i + 1) (k + len)
      (concat_prefix_payload_28 rows (i + 1))).
  {
    unfold copy_prefix_state_28.
    split.
    - destruct PreH10 as [[Hlo Hhi] _]. lia.
    - split.
      + reflexivity.
      + rewrite PreH14. unfold concat_prefix_len_28. reflexivity.
  }
  rewrite sizeof_ptr.
  change ((strings_pre + i * 4) # Ptr |-> row_ptr) with
    (StorePtrAsElement.storeA strings_pre i row_ptr).
  change (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
  split_pure_spatial.
  - replace (concat_prefix_payload_28 rows (i + 1)) with
      (out_l_2 ++ row_payload) by (symmetry; exact Hout_payload).
    replace (CharPtrArray2.full strings_pre strings_size_pre rows) with
      (CharPtrArray2.full strings_pre strings_size_pre (replace_Znth i (Znth i rows nil) rows))
      by (rewrite replace_Znth_Znth; reflexivity).
    sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
      strings_pre i strings_size_pre row_ptr rows (Znth i rows nil)).
    + entailer!.
    + sep_apply_r_atomic (CharArray.full_merge_to_full out k (k + len)
        out_l_2 row_payload).
      * entailer!.
      * replace (k + len - k) with len by lia.
        cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
        cancel (StorePtrAsElement.storeA strings_pre i row_ptr).
        cancel (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
        cancel (CharArray.full out k out_l_2).
        cancel (CharArray.full (out + k * sizeof(CHAR)) len row_payload).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_concatenate_entail_wit_16 : concatenate_entail_wit_16.
Proof.
  unfold concatenate_entail_wit_16.
  right.
  pre_process_default.
  assert (Hi: i = strings_size_pre) by lia.
  subst i.
  assert (Hcopy_final:
    copy_prefix_state_28 rows strings_size_pre k
      (concat_prefix_payload_28 rows strings_size_pre)).
  {
    unfold copy_prefix_state_28.
    split.
    - destruct PreH17 as [Hrows _]. lia.
    - split.
      + reflexivity.
      + rewrite PreH12. unfold concat_prefix_len_28. reflexivity.
  }
  assert (Htotal_final: total = k + 1).
  {
    destruct PreH9 as [_ Htotal].
    rewrite Htotal.
    rewrite PreH12.
    lia.
  }
  assert (Hfirstn_all: firstn (Z.to_nat strings_size_pre) rows = rows).
  {
    destruct PreH17 as [Hrows _].
    replace (Z.to_nat strings_size_pre) with (length rows).
    - apply firstn_all.
    - apply Nat2Z.inj.
      rewrite Z2Nat.id.
      + rewrite <- Hrows. symmetry. apply Zlength_correct.
      + rewrite <- Hrows. apply Zlength_nonneg.
  }
  assert (Hprefix_payload_final:
    concat_prefix_payload_28 rows strings_size_pre =
    concat_rows_payload_28 rows).
  {
    unfold concat_prefix_payload_28.
    rewrite Hfirstn_all.
    reflexivity.
  }
  assert (Hstring_append_empty: forall s, String.append s "" = s).
  {
    induction s as [|a s IH]; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hstring_of_app: forall a b,
    string_of_list_z_28 (a ++ b) =
    String.append (string_of_list_z_28 a) (string_of_list_z_28 b)).
  {
    induction a as [|x xs IH]; intros b; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hconcat_strings: forall rs,
    String.concat "" (rows_to_strings_z_28 rs) =
    string_of_list_z_28 (concat_rows_payload_28 rs)).
  {
    induction rs as [|r rs IH]; simpl.
    - reflexivity.
    - unfold row_string_z_28.
      rewrite Hstring_of_app.
      rewrite <- IH.
      destruct (rows_to_strings_z_28 rs) as [|s ss]; simpl.
      + rewrite Hstring_append_empty. reflexivity.
      + reflexivity.
  }
  assert (Hspec_final:
    problem_28_spec_z rows (concat_prefix_payload_28 rows strings_size_pre)).
  {
    unfold problem_28_spec_z, problem_28_spec.
    rewrite Hprefix_payload_final.
    apply Hconcat_strings.
  }
  entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_17 : concatenate_entail_wit_17.
Proof.
  unfold concatenate_entail_wit_17.
  right.
  pre_process_default.
  assert (Hk_len: k = Zlength out_l_2).
  {
    destruct PreH8 as [_ [_ Hpos]].
    exact Hpos.
  }
  Exists out_l_2.
  replace (Zlength out_l_2 + 1) with (k + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full out (k + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.
