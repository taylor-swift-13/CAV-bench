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
From SimpleC.EE.CAV.verify_20260630_20524211249_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260630_20524211249_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Ltac solve_p074_pure :=
  unfold total_prefix_state_74, total_prefix_len_z_74,
    rows_total_len_z_74, row_len_z_74, row_payload_z_74,
    string_length, rows_well_formed_74, problem_74_spec_z,
    problem_74_spec, rows_to_strings_z_74 in *;
  simpl in *; intuition subst; try lia; try nia; auto.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left; pre_process_default.
  assert (Hrow_nonneg: forall row, 0 <= row_len_z_74 row).
  { intro row. unfold row_len_z_74, string_length. apply Zlength_nonneg. }
  assert (Hstep: forall rows n, (n < length rows)%nat ->
    rows_total_len_z_74 (firstn n rows) + row_len_z_74 (nth n rows nil) =
    rows_total_len_z_74 (firstn (S n) rows)).
  {
    induction rows as [|a rs IH]; intros [|n] Hn; simpl in *; try lia; auto.
    replace (row_len_z_74 a + rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))
      with (row_len_z_74 a + (rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))) by lia.
    rewrite IH by lia. reflexivity.
  }
  assert (Hbound: forall rows n,
    0 <= rows_total_len_z_74 (firstn n rows) /\
    rows_total_len_z_74 (firstn n rows) <= rows_total_len_z_74 rows).
  {
    induction rows as [|a rs IH]; intros n; destruct n; simpl.
    - lia.
    - lia.
    - specialize (IH 0%nat). pose proof (Hrow_nonneg a). lia.
    - specialize (IH n). pose proof (Hrow_nonneg a). lia.
  }
  unfold rows_well_formed_74, total_prefix_state_74,
    total_prefix_len_z_74 in *; intuition subst.
  pose proof (Hbound rows1 (S (Z.to_nat i))) as Hb.
  rewrite <- (Hstep rows1 (Z.to_nat i)) in Hb.
  - replace (nth (Z.to_nat i) rows1 nil) with (Znth i rows1 nil) in Hb.
    + split_pures; entailer!; lia.
    + unfold Znth. destruct (Z.ltb i 0) eqn:Ei.
      * apply Z.ltb_lt in Ei; lia.
      * f_equal; lia.
  - rewrite Zlength_correct in *; lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left; pre_process_default.
  assert (Hrow_nonneg: forall row, 0 <= row_len_z_74 row).
  { intro row. unfold row_len_z_74, string_length. apply Zlength_nonneg. }
  assert (Hstep: forall rows n, (n < length rows)%nat ->
    rows_total_len_z_74 (firstn n rows) + row_len_z_74 (nth n rows nil) =
    rows_total_len_z_74 (firstn (S n) rows)).
  {
    induction rows as [|a rs IH]; intros [|n] Hn; simpl in *; try lia; auto.
    replace (row_len_z_74 a + rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))
      with (row_len_z_74 a + (rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))) by lia.
    rewrite IH by lia. reflexivity.
  }
  assert (Hbound: forall rows n,
    0 <= rows_total_len_z_74 (firstn n rows) /\
    rows_total_len_z_74 (firstn n rows) <= rows_total_len_z_74 rows).
  {
    induction rows as [|a rs IH]; intros n; destruct n; simpl.
    - lia.
    - lia.
    - specialize (IH 0%nat). pose proof (Hrow_nonneg a). lia.
    - specialize (IH n). pose proof (Hrow_nonneg a). lia.
  }
  unfold rows_well_formed_74, total_prefix_state_74,
    total_prefix_len_z_74 in *; intuition subst.
  pose proof (Hbound rows2 (S (Z.to_nat i))) as Hb.
  rewrite <- (Hstep rows2 (Z.to_nat i)) in Hb.
  - replace (nth (Z.to_nat i) rows2 nil) with (Znth i rows2 nil) in Hb.
    + split_pures; entailer!; lia.
    + unfold Znth. destruct (Z.ltb i 0) eqn:Ei.
      * apply Z.ltb_lt in Ei; lia.
      * f_equal; lia.
  - rewrite Zlength_correct in *; lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  left; pre_process_default; entailer!; solve_p074_pure.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH8.
  destruct PreH8 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  rewrite (Znth_indep rows1 i __default__List_Z nil) by lia.
  assert (Heq :
    CharArray.full row_ptr_2 (Zlength (Znth i rows1 nil)) (Znth i rows1 nil) =
    CharArray.full row_ptr_2
      (string_lib.string_length (row_payload_z_74 (Znth i rows1 nil)) + 1)
      (string_lib.c_string (row_payload_z_74 (Znth i rows1 nil)))).
  { f_equal.
    - pose proof (f_equal (@Zlength Z) Hc) as Hlen.
      rewrite Hlen. unfold string_lib.string_length, string_lib.c_string.
      change (Zlength (row_payload_z_74 (Znth i rows1 nil) +:: 0))
        with (Zlength (row_payload_z_74 (Znth i rows1 nil) ++ 0 :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    - exact Hc.
  }
  rewrite Heq. entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH7.
  destruct PreH7 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  left; pre_process_default; entailer!; solve_p074_pure.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH6.
  destruct PreH6 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  unfold store_string.
  assert (Heq :
    CharArray.full row_ptr
      (string_lib.string_length (row_payload_z_74 (Znth i rows1 nil)) + 1)
      (string_lib.c_string (row_payload_z_74 (Znth i rows1 nil))) =
    CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)).
  { f_equal.
    - pose proof (f_equal (@Zlength Z) Hc) as Hlen.
      rewrite Hlen. unfold string_lib.string_length, string_lib.c_string.
      change (Zlength (row_payload_z_74 (Znth i rows1 nil) +:: 0))
        with (Zlength (row_payload_z_74 (Znth i rows1 nil) ++ 0 :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    - symmetry; exact Hc.
  }
  rewrite Heq.
  split_pure_spatial.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
        (Znth i rows1 nil)) in Hmerge.
    rewrite sizeof_ptr.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - split_pures.
    + unfold total_prefix_state_74, total_prefix_len_z_74 in *.
      destruct PreH8 as [Hrange Hnum]. subst num1 len.
      split; [rewrite HZ; lia|].
      assert (Hstep: forall rows n, (n < length rows)%nat ->
        rows_total_len_z_74 (firstn n rows) + row_len_z_74 (nth n rows nil) =
        rows_total_len_z_74 (firstn (S n) rows)).
      { induction rows as [|a rs IH]; intros [|n] Hn'; simpl in *; try lia; auto.
        replace (row_len_z_74 a + rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))
          with (row_len_z_74 a + (rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))) by lia.
        rewrite IH by lia. reflexivity. }
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      rewrite <- (Hstep rows1 (Z.to_nat i)).
      * replace (nth (Z.to_nat i) rows1 nil) with (Znth i rows1 nil).
        -- lia.
        -- unfold Znth. destruct (Z.ltb i 0) eqn:Ei;
             [apply Z.ltb_lt in Ei; lia|reflexivity].
      * rewrite Zlength_correct in *; lia.
    + entailer!. subst len. unfold row_len_z_74. exact Hlt.
    + entailer!. subst len. unfold row_len_z_74, string_lib.string_length.
      apply Zlength_nonneg.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  left; pre_process_default.
  entailer!.
  - unfold total_prefix_state_74, total_prefix_len_z_74,
      rows_total_len_z_74 in *.
    subst num2.
    unfold rows_well_formed_74 in PreH8.
    intuition lia.
  - assert (i = lst1_size_pre) by lia.
    subst i. exact PreH9.
  - unfold rows_well_formed_74 in PreH8.
    intuition lia.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH10.
  destruct PreH10 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  rewrite (Znth_indep rows2 i __default__List_Z nil) by lia.
  assert (Heq :
    CharArray.full row_ptr_2 (Zlength (Znth i rows2 nil)) (Znth i rows2 nil) =
    CharArray.full row_ptr_2
      (string_lib.string_length (row_payload_z_74 (Znth i rows2 nil)) + 1)
      (string_lib.c_string (row_payload_z_74 (Znth i rows2 nil)))).
  { f_equal.
    - pose proof (f_equal (@Zlength Z) Hc) as Hlen.
      rewrite Hlen. unfold string_lib.string_length, string_lib.c_string.
      change (Zlength (row_payload_z_74 (Znth i rows2 nil) +:: 0))
        with (Zlength (row_payload_z_74 (Znth i rows2 nil) ++ 0 :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    - exact Hc.
  }
  rewrite Heq. entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH9.
  destruct PreH9 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Proof.
  left; pre_process_default; entailer!; solve_p074_pure.
Qed.

Lemma proof_of_total_match_entail_wit_11 : total_match_entail_wit_11.
Proof.
  right; pre_process_default.
  unfold rows_well_formed_74 in PreH8.
  destruct PreH8 as [HZ [Hn [Htot Hrow]]].
  pose proof (Hrow i ltac:(lia)) as [Hc [Hv Hlt]].
  unfold store_string.
  assert (Heq :
    CharArray.full row_ptr
      (string_lib.string_length (row_payload_z_74 (Znth i rows2 nil)) + 1)
      (string_lib.c_string (row_payload_z_74 (Znth i rows2 nil))) =
    CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)).
  { f_equal.
    - pose proof (f_equal (@Zlength Z) Hc) as Hlen.
      rewrite Hlen. unfold string_lib.string_length, string_lib.c_string.
      change (Zlength (row_payload_z_74 (Znth i rows2 nil) +:: 0))
        with (Zlength (row_payload_z_74 (Znth i rows2 nil) ++ 0 :: nil)).
      rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    - symmetry; exact Hc.
  }
  rewrite Heq.
  split_pure_spatial.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
        (Znth i rows2 nil)) in Hmerge.
    rewrite sizeof_ptr.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    entailer!.
  - split_pures.
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    destruct PreH6 as [Hrange Hnum]. subst num2 len.
    split; [rewrite HZ; lia|].
    assert (Hstep: forall rows n, (n < length rows)%nat ->
      rows_total_len_z_74 (firstn n rows) + row_len_z_74 (nth n rows nil) =
      rows_total_len_z_74 (firstn (S n) rows)).
    { induction rows as [|a rs IH]; intros [|n] Hn'; simpl in *; try lia; auto.
      replace (row_len_z_74 a + rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))
        with (row_len_z_74 a + (rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil))) by lia.
      rewrite IH by lia. reflexivity. }
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite <- (Hstep rows2 (Z.to_nat i)).
    + replace (nth (Z.to_nat i) rows2 nil) with (Znth i rows2 nil).
      * lia.
      * unfold Znth. destruct (Z.ltb i 0) eqn:Ei;
          [apply Z.ltb_lt in Ei; lia|reflexivity].
    + rewrite Zlength_correct in *; lia.
    + entailer!. subst len. unfold row_len_z_74. exact Hlt.
    + entailer!. subst len. unfold row_len_z_74, string_lib.string_length.
    apply Zlength_nonneg.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process_default.
  assert (Hstring_len: forall l,
    String.length (string_of_list_z_74 l) = length l).
  { induction l; simpl; auto. }
  assert (Hrow_string_len: forall row,
    String.length (row_string_z_74 row) = Z.to_nat (row_len_z_74 row)).
  { intro row.
    unfold row_string_z_74, row_len_z_74, string_lib.string_length.
    rewrite Hstring_len, Zlength_correct, Nat2Z.id. reflexivity. }
  assert (Hrows_nonneg: forall rows, 0 <= rows_total_len_z_74 rows).
  { induction rows; simpl; try lia.
    unfold row_len_z_74, string_lib.string_length in *.
    pose proof (Zlength_nonneg (row_payload_z_74 a)). lia. }
  assert (Hsum_acc: forall rows acc,
    fold_left (fun acc s => (acc + String.length s)%nat)
      (map row_string_z_74 rows) acc =
    (acc + Z.to_nat (rows_total_len_z_74 rows))%nat).
  { induction rows; intros acc; simpl.
    - lia.
    - rewrite IHrows, Hrow_string_len.
      rewrite Z2Nat.inj_add.
      + lia.
      + unfold row_len_z_74, string_lib.string_length.
        apply Zlength_nonneg.
      + apply Hrows_nonneg. }
  assert (Hsum: forall rows,
    fold_left (fun acc s => (acc + String.length s)%nat)
      (map row_string_z_74 rows) 0%nat =
    Z.to_nat (rows_total_len_z_74 rows)).
  { intro rows. specialize (Hsum_acc rows 0%nat). simpl in Hsum_acc.
    exact Hsum_acc. }
  unfold total_prefix_state_74, total_prefix_len_z_74 in PreH8, PreH9.
  unfold rows_well_formed_74 in PreH10, PreH11.
  destruct PreH8 as [_ Hnum1].
  destruct PreH9 as [_ Hnum2].
  destruct PreH10 as [HZ1 [Hn1 [Htot1 _]]].
  destruct PreH11 as [HZ2 [Hn2 [Htot2 _]]].
  assert (Hi: i = Zlength rows2) by lia.
  assert (Hlen1: Z.to_nat lst1_size_pre = length rows1).
  { apply Nat2Z.inj. rewrite Z2Nat.id by lia.
    rewrite <- HZ1. apply Zlength_correct. }
  assert (Hlen2: Z.to_nat (Zlength rows2) = length rows2).
  { rewrite Zlength_correct, Nat2Z.id. reflexivity. }
  assert (Hnum1_full: num1 = rows_total_len_z_74 rows1).
  { rewrite Hnum1, Hlen1, firstn_all. reflexivity. }
  assert (Hnum2_full: num2 = rows_total_len_z_74 rows2).
  { rewrite Hnum2, Hi, Hlen2, firstn_all. reflexivity. }
  assert (Hspec: problem_74_spec_z rows1 rows2 rows1).
  { unfold problem_74_spec_z, problem_74_spec, rows_to_strings_z_74.
    left; split; [repeat rewrite Hsum; apply Z2Nat.inj_le; lia|reflexivity]. }
  Left.
  Exists lst1_pre rows1 lst1_size_pre.
  entailer!; solve_p074_pure.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process_default.
  assert (Hstring_len: forall l,
    String.length (string_of_list_z_74 l) = length l).
  { induction l; simpl; auto. }
  assert (Hrow_string_len: forall row,
    String.length (row_string_z_74 row) = Z.to_nat (row_len_z_74 row)).
  { intro row.
    unfold row_string_z_74, row_len_z_74, string_lib.string_length.
    rewrite Hstring_len, Zlength_correct, Nat2Z.id. reflexivity. }
  assert (Hrows_nonneg: forall rows, 0 <= rows_total_len_z_74 rows).
  { induction rows; simpl; try lia.
    unfold row_len_z_74, string_lib.string_length in *.
    pose proof (Zlength_nonneg (row_payload_z_74 a)). lia. }
  assert (Hsum_acc: forall rows acc,
    fold_left (fun acc s => (acc + String.length s)%nat)
      (map row_string_z_74 rows) acc =
    (acc + Z.to_nat (rows_total_len_z_74 rows))%nat).
  { induction rows; intros acc; simpl.
    - lia.
    - rewrite IHrows, Hrow_string_len.
      rewrite Z2Nat.inj_add.
      + lia.
      + unfold row_len_z_74, string_lib.string_length.
        apply Zlength_nonneg.
      + apply Hrows_nonneg. }
  assert (Hsum: forall rows,
    fold_left (fun acc s => (acc + String.length s)%nat)
      (map row_string_z_74 rows) 0%nat =
    Z.to_nat (rows_total_len_z_74 rows)).
  { intro rows. specialize (Hsum_acc rows 0%nat). simpl in Hsum_acc.
    exact Hsum_acc. }
  unfold total_prefix_state_74, total_prefix_len_z_74 in PreH8, PreH9.
  unfold rows_well_formed_74 in PreH10, PreH11.
  destruct PreH8 as [_ Hnum1].
  destruct PreH9 as [_ Hnum2].
  destruct PreH10 as [HZ1 [Hn1 [Htot1 _]]].
  destruct PreH11 as [HZ2 [Hn2 [Htot2 _]]].
  assert (Hi: i = Zlength rows2) by lia.
  assert (Hlen1: Z.to_nat lst1_size_pre = length rows1).
  { apply Nat2Z.inj. rewrite Z2Nat.id by lia.
    rewrite <- HZ1. apply Zlength_correct. }
  assert (Hlen2: Z.to_nat (Zlength rows2) = length rows2).
  { rewrite Zlength_correct, Nat2Z.id. reflexivity. }
  assert (Hnum1_full: num1 = rows_total_len_z_74 rows1).
  { rewrite Hnum1, Hlen1, firstn_all. reflexivity. }
  assert (Hnum2_full: num2 = rows_total_len_z_74 rows2).
  { rewrite Hnum2, Hi, Hlen2, firstn_all. reflexivity. }
  assert (Hspec: problem_74_spec_z rows1 rows2 rows2).
  { unfold problem_74_spec_z, problem_74_spec, rows_to_strings_z_74.
    right; split; [repeat rewrite Hsum; apply Z2Nat.inj_lt; lia|reflexivity]. }
  Right.
  Exists lst2_pre rows2 lst2_size_pre.
  entailer!; solve_p074_pure.
Qed.
