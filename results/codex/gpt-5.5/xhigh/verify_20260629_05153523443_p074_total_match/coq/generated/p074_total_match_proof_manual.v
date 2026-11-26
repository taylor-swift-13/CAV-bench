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
From SimpleC.EE.CAV.verify_20260629_05153523443_p074_total_match Require Import p074_total_match_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left; pre_process_default; try entailer!.
  all: unfold rows_well_formed_74, total_prefix_state_74,
    total_prefix_len_z_74, row_len_z_74 in *;
    simpl in *; intuition; subst; try lia.
  - pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows1 nil))).
    lia.
  - assert (Hrows_total_len_nonneg : forall rs, 0 <= rows_total_len_z_74 rs).
    { induction rs as [|r rs IHrs]; simpl.
      - lia.
      - unfold row_len_z_74.
        pose proof (string_length_nonneg (row_payload_z_74 r)); lia. }
    assert (Hrows_total_len_app : forall xs ys,
      rows_total_len_z_74 (@app (list Z) xs ys) =
      rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    { induction xs as [|x xs IHxs]; intros ys; simpl.
      - lia.
      - rewrite IHxs. lia. }
    assert (Hsplit_rows1 :
      rows1 = @app (list Z) (firstn (Z.to_nat i) rows1)
              (Znth i rows1 nil :: skipn (S (Z.to_nat i)) rows1)).
    { rewrite (list_split_nth (list Z) (Z.to_nat i) rows1 nil) at 1 by
        (rewrite Zlength_correct in *; lia).
      unfold Znth. reflexivity. }
    assert (Htotal_decomp :
      rows_total_len_z_74 rows1 =
      rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
      row_len_z_74 (Znth i rows1 nil) +
      rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)).
    { rewrite Hsplit_rows1 at 1.
      rewrite Hrows_total_len_app.
      simpl. lia. }
    assert (Hstep_bound :
      rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
      string_length (row_payload_z_74 (Znth i rows1 nil)) <=
      rows_total_len_z_74 rows1).
    { rewrite Htotal_decomp.
      unfold row_len_z_74.
      pose proof (Hrows_total_len_nonneg (skipn (S (Z.to_nat i)) rows1)).
      lia. }
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left; pre_process_default; try entailer!.
  all: unfold rows_well_formed_74, total_prefix_state_74,
    total_prefix_len_z_74, row_len_z_74 in *;
    simpl in *; intuition; subst; try lia.
  - assert (Hrows_total_len_nonneg : forall rs, 0 <= rows_total_len_z_74 rs).
    { induction rs as [|r rs IHrs]; simpl.
      - lia.
      - unfold row_len_z_74.
        pose proof (string_length_nonneg (row_payload_z_74 r)); lia. }
    pose proof (Hrows_total_len_nonneg (firstn (Z.to_nat i) rows2)).
    pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows2 nil))).
    lia.
  - assert (Hrows_total_len_nonneg : forall rs, 0 <= rows_total_len_z_74 rs).
    { induction rs as [|r rs IHrs]; simpl.
      - lia.
      - unfold row_len_z_74.
        pose proof (string_length_nonneg (row_payload_z_74 r)); lia. }
    assert (Hrows_total_len_app : forall xs ys,
      rows_total_len_z_74 (@app (list Z) xs ys) =
      rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    { induction xs as [|x xs IHxs]; intros ys; simpl.
      - lia.
      - rewrite IHxs. lia. }
    assert (Hsplit_rows2 :
      rows2 = @app (list Z) (firstn (Z.to_nat i) rows2)
              (Znth i rows2 nil :: skipn (S (Z.to_nat i)) rows2)).
    { rewrite (list_split_nth (list Z) (Z.to_nat i) rows2 nil) at 1 by
        (rewrite Zlength_correct in *; lia).
      unfold Znth. reflexivity. }
    assert (Htotal_decomp :
      rows_total_len_z_74 rows2 =
      rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
      row_len_z_74 (Znth i rows2 nil) +
      rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)).
    { rewrite Hsplit_rows2 at 1.
      rewrite Hrows_total_len_app.
      simpl. lia. }
    assert (Hstep_bound :
      rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
      string_length (row_payload_z_74 (Znth i rows2 nil)) <=
      rows_total_len_z_74 rows2).
    { rewrite Htotal_decomp.
      unfold row_len_z_74.
      pose proof (Hrows_total_len_nonneg (skipn (S (Z.to_nat i)) rows2)).
      lia. }
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  left; pre_process_default; try entailer!.
  unfold rows_well_formed_74, total_prefix_state_74, total_prefix_len_z_74 in *.
  simpl; intuition; lia.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
        (Znth i rows1 nil)).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  left.
  pre_process_default; try entailer!.
  all: unfold rows_well_formed_74 in PreH3;
       destruct PreH3 as [Hrows_len [Hrows_bound [Htotal_bound Hrow_wf]]].
  all: specialize (Hrow_wf i ltac:(lia)); simpl in Hrow_wf;
       destruct Hrow_wf as [Hrow_eq [Hrow_valid Hrow_len_bound]].
  all: try lia.
  all: unfold row_len_z_74, store_string.
  all: try rewrite <- Hrow_eq.
  all: try assert (Hlen_eq : Zlength (Znth i rows1 nil) =
        string_length (row_payload_z_74 (Znth i rows1 nil)) + 1) by
        (rewrite Hrow_eq at 1; unfold c_string, string_length;
         rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  all: try rewrite Hlen_eq.
  all: entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  left.
  pre_process_default.
  assert (Hrows1_wf : rows_well_formed_74 rows1 lst1_size_pre) by exact PreH3.
  unfold rows_well_formed_74 in PreH3.
  destruct PreH3 as [Hrows_len [Hrows_bound [Htotal_bound Hrow_wf]]].
  specialize (Hrow_wf i ltac:(lia)); simpl in Hrow_wf.
  destruct Hrow_wf as [Hrow_eq [Hrow_valid Hrow_len_bound]].
  pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows1 nil)))
    as Hpayload_len_nonneg.
  assert (Hlen_eq : Zlength (Znth i rows1 nil) =
      string_length (row_payload_z_74 (Znth i rows1 nil)) + 1).
  { rewrite Hrow_eq at 1.
    unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  assert (Hrows_total_len_nonneg : forall rs, 0 <= rows_total_len_z_74 rs).
  { induction rs as [|r rs IHrs]; simpl.
    - lia.
    - unfold row_len_z_74.
      pose proof (string_length_nonneg (row_payload_z_74 r)); lia. }
  assert (Hrows_total_len_app : forall xs ys,
    rows_total_len_z_74 (xs ++ ys) =
    rows_total_len_z_74 xs + rows_total_len_z_74 ys).
  { induction xs as [|x xs IHxs]; intros ys; simpl.
    - lia.
    - rewrite IHxs. lia. }
  assert (Hsplit_rows1 :
    rows1 = @app (list Z) (firstn (Z.to_nat i) rows1)
              (Znth i rows1 nil :: skipn (S (Z.to_nat i)) rows1)).
  { rewrite (list_split_nth (list Z) (Z.to_nat i) rows1 nil) at 1 by
      (rewrite Zlength_correct in *; lia).
    unfold Znth. reflexivity. }
  assert (Hfirstn_succ :
    firstn (Z.to_nat (i + 1)) rows1 =
    @app (list Z) (firstn (Z.to_nat i) rows1) (Znth i rows1 nil :: nil)).
  { rewrite Hsplit_rows1 at 1.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows1))%nat
      with 1%nat by
      (rewrite length_firstn; rewrite Zlength_correct in Hrows_len; lia).
    simpl. reflexivity. }
  assert (Hprefix_step :
    total_prefix_len_z_74 rows1 (i + 1) =
    total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 nil)).
  { unfold total_prefix_len_z_74.
    rewrite Hfirstn_succ.
    rewrite Hrows_total_len_app.
    simpl.
    unfold row_len_z_74.
    lia. }
  assert (Htotal_decomp :
    rows_total_len_z_74 rows1 =
    rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
    row_len_z_74 (Znth i rows1 nil) +
    rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)).
  { rewrite Hsplit_rows1 at 1.
    rewrite Hrows_total_len_app.
    simpl.
    lia. }
  assert (Hstep_bound :
    rows_total_len_z_74 (firstn (Z.to_nat i) rows1) +
    row_len_z_74 (Znth i rows1 nil) <= rows_total_len_z_74 rows1).
  { rewrite Htotal_decomp.
    pose proof (Hrows_total_len_nonneg (skipn (S (Z.to_nat i)) rows1)).
    lia. }
  replace (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
    (Znth i rows1 nil)) with
    (CharArray.full row_ptr
      (string_length (row_payload_z_74 (Znth i rows1 nil)) + 1)
      (c_string (row_payload_z_74 (Znth i rows1 nil)))).
  2:{ f_equal; [symmetry; exact Hlen_eq | symmetry; exact Hrow_eq]. }
  unfold store_string.
  entailer!.
  all: unfold total_prefix_state_74, total_prefix_len_z_74,
    row_len_z_74 in *; try lia.
  all: try solve [exact Hrows2_wf].
  all: try lia.
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  left.
  pre_process_default.
  split_pure_spatial.
  - replace (CharPtrArray2.full lst1_pre lst1_size_pre rows1) with
      (CharPtrArray2.full lst1_pre lst1_size_pre
        (replace_Znth i (Znth i rows1 nil) rows1)).
    2:{ rewrite replace_Znth_Znth by lia. reflexivity. }
    sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
      lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)).
    + dump_pre_spatial; lia.
    + unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      change (CharPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
        (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
          (Znth i rows1 nil)).
      cancel (CharPtrArray2.missing_i lst1_pre lst1_size_pre i row_ptr rows1).
      cancel ((lst1_pre + i * 4) # Ptr |-> row_ptr).
      cancel (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)).
      cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - entailer!.
    all: unfold total_prefix_state_74, total_prefix_len_z_74 in *;
      intuition; subst; simpl; try lia.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  left.
  pre_process_default.
  assert (Hi_eq : i = lst1_size_pre) by lia.
  subst i.
  entailer!.
  all: unfold rows_well_formed_74, total_prefix_state_74,
    total_prefix_len_z_74 in *; simpl in *; intuition; subst; try lia.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
        (Znth i rows2 nil)).
    entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof.
  left.
  pre_process_default; try entailer!.
  all: unfold rows_well_formed_74 in PreH4;
       destruct PreH4 as [Hrows_len [Hrows_bound [Htotal_bound Hrow_wf]]].
  all: specialize (Hrow_wf i ltac:(lia)); simpl in Hrow_wf;
       destruct Hrow_wf as [Hrow_eq [Hrow_valid Hrow_len_bound]].
  all: try lia.
  all: unfold row_len_z_74, store_string.
  all: try rewrite <- Hrow_eq.
  all: try assert (Hlen_eq : Zlength (Znth i rows2 nil) =
        string_length (row_payload_z_74 (Znth i rows2 nil)) + 1) by
        (rewrite Hrow_eq at 1; unfold c_string, string_length;
         rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  all: try rewrite Hlen_eq.
  all: entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_11 : total_match_entail_wit_11.
Proof.
  left.
  pre_process_default.
  assert (Hrows2_wf : rows_well_formed_74 rows2 lst2_size_pre) by exact PreH4.
  unfold rows_well_formed_74 in PreH4.
  destruct PreH4 as [Hrows_len [Hrows_bound [Htotal_bound Hrow_wf]]].
  specialize (Hrow_wf i ltac:(lia)); simpl in Hrow_wf.
  destruct Hrow_wf as [Hrow_eq [Hrow_valid Hrow_len_bound]].
  pose proof (string_length_nonneg (row_payload_z_74 (Znth i rows2 nil)))
    as Hpayload_len_nonneg.
  assert (Hlen_eq : Zlength (Znth i rows2 nil) =
      string_length (row_payload_z_74 (Znth i rows2 nil)) + 1).
  { rewrite Hrow_eq at 1.
    unfold c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia. }
  assert (Hrows_total_len_nonneg : forall rs, 0 <= rows_total_len_z_74 rs).
  { induction rs as [|r rs IHrs]; simpl.
    - lia.
    - unfold row_len_z_74.
      pose proof (string_length_nonneg (row_payload_z_74 r)); lia. }
  assert (Hrows_total_len_app : forall xs ys,
    rows_total_len_z_74 (xs ++ ys) =
    rows_total_len_z_74 xs + rows_total_len_z_74 ys).
  { induction xs as [|x xs IHxs]; intros ys; simpl.
    - lia.
    - rewrite IHxs. lia. }
  assert (Hsplit_rows2 :
    rows2 = @app (list Z) (firstn (Z.to_nat i) rows2)
              (Znth i rows2 nil :: skipn (S (Z.to_nat i)) rows2)).
  { rewrite (list_split_nth (list Z) (Z.to_nat i) rows2 nil) at 1 by
      (rewrite Zlength_correct in *; lia).
    unfold Znth. reflexivity. }
  assert (Hfirstn_succ :
    firstn (Z.to_nat (i + 1)) rows2 =
    @app (list Z) (firstn (Z.to_nat i) rows2) (Znth i rows2 nil :: nil)).
  { rewrite Hsplit_rows2 at 1.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows2))%nat
      with 1%nat by
      (rewrite length_firstn; rewrite Zlength_correct in Hrows_len; lia).
    simpl. reflexivity. }
  assert (Hprefix_step :
    total_prefix_len_z_74 rows2 (i + 1) =
    total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 nil)).
  { unfold total_prefix_len_z_74.
    rewrite Hfirstn_succ.
    rewrite Hrows_total_len_app.
    simpl.
    unfold row_len_z_74.
    lia. }
  assert (Htotal_decomp :
    rows_total_len_z_74 rows2 =
    rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
    row_len_z_74 (Znth i rows2 nil) +
    rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)).
  { rewrite Hsplit_rows2 at 1.
    rewrite Hrows_total_len_app.
    simpl.
    lia. }
  assert (Hstep_bound :
    rows_total_len_z_74 (firstn (Z.to_nat i) rows2) +
    row_len_z_74 (Znth i rows2 nil) <= rows_total_len_z_74 rows2).
  { rewrite Htotal_decomp.
    pose proof (Hrows_total_len_nonneg (skipn (S (Z.to_nat i)) rows2)).
    lia. }
  assert (Hnum2_len_bounds : 0 <= num2 + len <= INT_MAX).
  { assert (Hprefix_i : total_prefix_state_74 rows2 i num2) by exact PreH7.
    assert (Hlen_row : len = row_len_z_74 (Znth i rows2 nil)) by exact PreH8.
    unfold total_prefix_state_74, total_prefix_len_z_74 in Hprefix_i.
    unfold row_len_z_74 in Hlen_row.
    destruct Hprefix_i as [_ Hnum2].
    subst num2 len.
    pose proof (Hrows_total_len_nonneg (firstn (Z.to_nat i) rows2)).
    lia. }
  replace (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
    (Znth i rows2 nil)) with
    (CharArray.full row_ptr
      (string_length (row_payload_z_74 (Znth i rows2 nil)) + 1)
      (c_string (row_payload_z_74 (Znth i rows2 nil)))).
  2:{ f_equal; [symmetry; exact Hlen_eq | symmetry; exact Hrow_eq]. }
  unfold store_string.
  entailer!.
  all: unfold total_prefix_state_74, total_prefix_len_z_74,
    row_len_z_74 in *; try lia.
  all: try solve [exact Hrows2_wf].
  all: try lia.
Qed.

Lemma proof_of_total_match_entail_wit_12 : total_match_entail_wit_12.
Proof.
  left.
  pre_process_default.
  assert (Hnum1_bounds : 0 <= num1 <= INT_MAX).
  { unfold rows_well_formed_74 in PreH3.
    destruct PreH3 as [Hrows1_len [_ [Hrows1_total _]]].
    unfold total_prefix_state_74, total_prefix_len_z_74 in PreH6.
    destruct PreH6 as [_ Hnum1].
    subst num1.
    replace (firstn (Z.to_nat lst1_size_pre) rows1) with rows1.
    - exact Hrows1_total.
    - symmetry. apply firstn_all2.
      rewrite Zlength_correct in Hrows1_len. lia. }
  split_pure_spatial.
  - replace (CharPtrArray2.full lst2_pre lst2_size_pre rows2) with
      (CharPtrArray2.full lst2_pre lst2_size_pre
        (replace_Znth i (Znth i rows2 nil) rows2)).
    2:{ rewrite replace_Znth_Znth by lia. reflexivity. }
    sep_apply_r_atomic (CharPtrArray2.missing_i_merge_to_full
      lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)).
    + dump_pre_spatial; lia.
    + unfold StorePtrAsElement.storeA.
      rewrite sizeof_ptr.
      change (CharPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
        (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
          (Znth i rows2 nil)).
      cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
      cancel (CharPtrArray2.missing_i lst2_pre lst2_size_pre i row_ptr rows2).
      cancel ((lst2_pre + i * 4) # Ptr |-> row_ptr).
      cancel (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)).
  - entailer!.
    all: unfold total_prefix_state_74, total_prefix_len_z_74 in *;
      intuition; subst; simpl; try lia.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process.
  assert (Hrows1_size_bound : 0 <= lst1_size_pre <= 100).
  { assert (Hwf1 : rows_well_formed_74 rows1 lst1_size_pre) by exact PreH6.
    unfold rows_well_formed_74 in Hwf1.
    intuition. }
  assert (Hstring_len_nat : forall xs,
    String.length (string_of_list_z_74 xs) = length xs).
  { induction xs as [|x xs IHxs]; simpl; congruence. }
  assert (Hrows_sum_z : forall rows,
    Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
      (rows_to_strings_z_74 rows) 0%nat) = rows_total_len_z_74 rows).
  { assert (Hrows_sum_z_acc : forall rows (acc : nat),
      Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
        (map row_string_z_74 rows) acc) =
      Z.of_nat acc + rows_total_len_z_74 rows).
    { induction rows as [|row rows IHrows]; intros acc; simpl.
      - lia.
      - rewrite IHrows.
        rewrite Nat2Z.inj_add.
        unfold row_string_z_74, row_len_z_74, string_length.
        rewrite Hstring_len_nat.
        rewrite Zlength_correct.
        lia. }
    intro rows.
    unfold rows_to_strings_z_74.
    rewrite Hrows_sum_z_acc.
    lia. }
  assert (Hnum1_total : num1 = rows_total_len_z_74 rows1).
  { assert (Hwf1 : rows_well_formed_74 rows1 lst1_size_pre) by exact PreH6.
    assert (Hprefix1 : total_prefix_state_74 rows1 lst1_size_pre num1)
      by exact PreH9.
    unfold rows_well_formed_74 in Hwf1.
    unfold total_prefix_state_74, total_prefix_len_z_74 in Hprefix1.
    destruct Hwf1 as [Hrows1_len _].
    destruct Hprefix1 as [_ Hnum1].
    subst num1.
    replace (firstn (Z.to_nat lst1_size_pre) rows1) with rows1.
    - reflexivity.
    - symmetry. apply firstn_all2.
      rewrite Zlength_correct in Hrows1_len. lia. }
  assert (Hnum2_total : num2 = rows_total_len_z_74 rows2).
  { assert (Hwf2 : rows_well_formed_74 rows2 lst2_size_pre) by exact PreH7.
    assert (Hprefix2 : total_prefix_state_74 rows2 i num2) by exact PreH10.
    unfold rows_well_formed_74 in Hwf2.
    unfold total_prefix_state_74, total_prefix_len_z_74 in Hprefix2.
    destruct Hwf2 as [Hrows2_len _].
    destruct Hprefix2 as [_ Hnum2].
    assert (Hi_len : i = Zlength rows2) by lia.
    subst i num2.
    replace (firstn (Z.to_nat (Zlength rows2)) rows2) with rows2.
    - reflexivity.
    - symmetry. apply firstn_all2.
      rewrite Zlength_correct. lia. }
  assert (Hspec : problem_74_spec_z rows1 rows2 rows1).
  { unfold problem_74_spec_z, problem_74_spec.
    left. split; [|reflexivity].
    apply Nat2Z.inj_le.
    rewrite !Hrows_sum_z.
    rewrite <- Hnum1_total, <- Hnum2_total.
    lia. }
  Left.
  Exists lst1_pre rows1 lst1_size_pre.
  split_pure_spatial.
  - cancel (((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> lst1_pre)).
    cancel (((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst1_size_pre)).
    cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try exact Hspec.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process.
  assert (Hrows2_size_bound : 0 <= lst2_size_pre <= 100).
  { assert (Hwf2 : rows_well_formed_74 rows2 lst2_size_pre) by exact PreH7.
    unfold rows_well_formed_74 in Hwf2.
    intuition. }
  assert (Hstring_len_nat : forall xs,
    String.length (string_of_list_z_74 xs) = length xs).
  { induction xs as [|x xs IHxs]; simpl; congruence. }
  assert (Hrows_sum_z : forall rows,
    Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
      (rows_to_strings_z_74 rows) 0%nat) = rows_total_len_z_74 rows).
  { assert (Hrows_sum_z_acc : forall rows (acc : nat),
      Z.of_nat (fold_left (fun acc s => (acc + String.length s)%nat)
        (map row_string_z_74 rows) acc) =
      Z.of_nat acc + rows_total_len_z_74 rows).
    { induction rows as [|row rows IHrows]; intros acc; simpl.
      - lia.
      - rewrite IHrows.
        rewrite Nat2Z.inj_add.
        unfold row_string_z_74, row_len_z_74, string_length.
        rewrite Hstring_len_nat.
        rewrite Zlength_correct.
        lia. }
    intro rows.
    unfold rows_to_strings_z_74.
    rewrite Hrows_sum_z_acc.
    lia. }
  assert (Hnum1_total : num1 = rows_total_len_z_74 rows1).
  { assert (Hwf1 : rows_well_formed_74 rows1 lst1_size_pre) by exact PreH6.
    assert (Hprefix1 : total_prefix_state_74 rows1 lst1_size_pre num1)
      by exact PreH9.
    unfold rows_well_formed_74 in Hwf1.
    unfold total_prefix_state_74, total_prefix_len_z_74 in Hprefix1.
    destruct Hwf1 as [Hrows1_len _].
    destruct Hprefix1 as [_ Hnum1].
    subst num1.
    replace (firstn (Z.to_nat lst1_size_pre) rows1) with rows1.
    - reflexivity.
    - symmetry. apply firstn_all2.
      rewrite Zlength_correct in Hrows1_len. lia. }
  assert (Hnum2_total : num2 = rows_total_len_z_74 rows2).
  { assert (Hwf2 : rows_well_formed_74 rows2 lst2_size_pre) by exact PreH7.
    assert (Hprefix2 : total_prefix_state_74 rows2 i num2) by exact PreH10.
    unfold rows_well_formed_74 in Hwf2.
    unfold total_prefix_state_74, total_prefix_len_z_74 in Hprefix2.
    destruct Hwf2 as [Hrows2_len _].
    destruct Hprefix2 as [_ Hnum2].
    assert (Hi_len : i = Zlength rows2) by lia.
    subst i num2.
    replace (firstn (Z.to_nat (Zlength rows2)) rows2) with rows2.
    - reflexivity.
    - symmetry. apply firstn_all2.
      rewrite Zlength_correct. lia. }
  assert (Hspec : problem_74_spec_z rows1 rows2 rows2).
  { unfold problem_74_spec_z, problem_74_spec.
    right. split; [|reflexivity].
    apply Nat2Z.inj_lt.
    rewrite !Hrows_sum_z.
    rewrite <- Hnum1_total, <- Hnum2_total.
    lia. }
  Right.
  Exists lst2_pre rows2 lst2_size_pre.
  split_pure_spatial.
  - cancel (((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> lst2_pre)).
    cancel (((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> lst2_size_pre)).
    cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try exact Hspec.
Qed.
