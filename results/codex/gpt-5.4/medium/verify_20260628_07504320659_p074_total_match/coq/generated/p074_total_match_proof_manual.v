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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.CAV.verify_20260628_07504320659_p074_total_match Require Import p074_total_match_goal.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left.
  pre_process.
  split.
  - destruct PreH6 as [Hrowslen [_ [Hwhole Hrow]]].
    destruct PreH4 as [[Hi_lo Hi_hi] Hprefix].
    subst len.
    assert (Hi1 : 0 <= i + 1 <= lst1_size_pre) by lia.
    assert (Hsplit_rows0 :
      rows1 =
      (firstn (Z.to_nat i) rows1 ++
       Znth i rows1 nil :: skipn (S (Z.to_nat i)) rows1)%list).
    {
      apply (list_split_nth _ (Z.to_nat i) rows1 nil).
      rewrite Zlength_correct in Hrowslen.
      nia.
    }
    assert (Hsplit_rows1 :
      firstn (Z.to_nat (i + 1)) rows1 =
      (firstn (Z.to_nat i) rows1 ++ Znth i rows1 nil :: nil)%list).
    {
      rewrite Hsplit_rows0 at 1.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hlen_firstn : length (firstn (Z.to_nat i) rows1) = Z.to_nat i).
      {
        rewrite length_firstn.
        rewrite Zlength_correct in Hrowslen.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite length_firstn.
        lia.
      }
      rewrite Hlen_firstn.
      replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      simpl.
      reflexivity.
    }
    assert (Hrows_total_app :
      forall xs ys,
        rows_total_len_z_74 (xs ++ ys) =
        rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    {
      intros xs ys.
      induction xs as [| x xs IH]; simpl; lia.
    }
    assert (Hrow_nonneg :
      forall k, 0 <= k < lst1_size_pre ->
      0 <= row_len_z_74 (Znth k rows1 nil)).
    {
      intros k Hk.
      specialize (Hrow k Hk).
      destruct Hrow as [_ [Hvalid _]].
      unfold row_len_z_74.
      apply string_length_nonneg.
    }
    assert (Hrows_total_nonneg :
      forall xs, 0 <= rows_total_len_z_74 xs).
    {
      intro xs.
      induction xs as [| x xs IH]; simpl; try lia.
      unfold row_len_z_74.
      pose proof (string_length_nonneg (row_payload_z_74 x)).
      nia.
    }
    assert (Hprefix_next :
      total_prefix_len_z_74 rows1 (i + 1) =
      total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 nil)).
    {
      unfold total_prefix_len_z_74.
      rewrite Hsplit_rows1.
      rewrite Hrows_total_app.
      simpl.
      lia.
    }
    assert (Hdecomp :
      rows_total_len_z_74 rows1 =
      total_prefix_len_z_74 rows1 (i + 1) +
      rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)).
    {
      unfold total_prefix_len_z_74.
      rewrite Hsplit_rows0.
      rewrite Hsplit_rows1.
      rewrite Hrows_total_app.
      rewrite Hrows_total_app.
      simpl.
      nia.
    }
    rewrite Hprefix, Hprefix_next.
    assert (0 <= rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1))
      by apply Hrows_total_nonneg.
    lia.
  - lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left.
  pre_process.
  split.
  - destruct PreH7 as [Hrowslen [_ [Hwhole Hrow]]].
    destruct PreH5 as [[Hi_lo Hi_hi] Hprefix].
    subst len.
    assert (Hi1 : 0 <= i + 1 <= lst2_size_pre) by lia.
    assert (Hsplit_rows0 :
      rows2 =
      (firstn (Z.to_nat i) rows2 ++
       Znth i rows2 nil :: skipn (S (Z.to_nat i)) rows2)%list).
    {
      apply (list_split_nth _ (Z.to_nat i) rows2 nil).
      rewrite Zlength_correct in Hrowslen.
      lia.
    }
    assert (Hsplit_rows1 :
      firstn (Z.to_nat (i + 1)) rows2 =
      (firstn (Z.to_nat i) rows2 ++ Znth i rows2 nil :: nil)%list).
    {
      rewrite Hsplit_rows0 at 1.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hlen_firstn : length (firstn (Z.to_nat i) rows2) = Z.to_nat i).
      {
        rewrite length_firstn.
        rewrite Zlength_correct in Hrowslen.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite length_firstn.
        lia.
      }
      rewrite Hlen_firstn.
      replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      simpl.
      reflexivity.
    }
    assert (Hrows_total_app :
      forall xs ys,
        rows_total_len_z_74 (xs ++ ys) =
        rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    {
      intros xs ys.
      induction xs as [| x xs IH]; simpl; lia.
    }
    assert (Hrows_total_nonneg :
      forall xs, 0 <= rows_total_len_z_74 xs).
    {
      intro xs.
      induction xs as [| x xs IH]; simpl; try lia.
      unfold row_len_z_74.
      pose proof (string_length_nonneg (row_payload_z_74 x)).
      lia.
    }
    assert (Hprefix_next :
      total_prefix_len_z_74 rows2 (i + 1) =
      total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 nil)).
    {
      unfold total_prefix_len_z_74.
      rewrite Hsplit_rows1.
      rewrite Hrows_total_app.
      simpl.
      lia.
    }
    assert (Hdecomp :
      rows_total_len_z_74 rows2 =
      total_prefix_len_z_74 rows2 (i + 1) +
      rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)).
    {
      unfold total_prefix_len_z_74.
      rewrite Hsplit_rows0.
      rewrite Hsplit_rows1.
      rewrite Hrows_total_app.
      rewrite Hrows_total_app.
      simpl.
      nia.
    }
    rewrite Hprefix, Hprefix_next.
    assert (0 <= rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2))
      by apply Hrows_total_nonneg.
    lia.
  - lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  right.
  pre_process.
  unfold total_prefix_state_74, total_prefix_len_z_74.
  simpl.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  right.
  pre_process.
  destruct PreH7 as [Hrowslen [_ [_ Hrow]]].
  assert (Hk : 0 <= i < lst1_size_pre) by lia.
  specialize (Hrow i Hk).
  destruct Hrow as [Hroweq [_ _]].
  rewrite (Znth_indep rows1 i nil __default__List_Z) by lia.
  rewrite Hroweq.
  rewrite c_string_Zlength.
  cancel.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  right.
  pre_process.
  destruct PreH6 as [Hrowslen [_ [_ Hrow]]].
  assert (Hk : 0 <= i < lst1_size_pre) by lia.
  specialize (Hrow i Hk).
  destruct Hrow as [Hroweq [Hvalid Hbound]].
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  right.
  pre_process.
  unfold row_len_z_74.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - destruct PreH7 as [Hrowslen [_ [_ Hrow]]].
    destruct PreH5 as [[Hi_lo Hi_hi] Hprefix].
    subst len.
    unfold total_prefix_state_74.
    split; [lia|].
    assert (Hsplit_rows0 :
      rows1 =
      (firstn (Z.to_nat i) rows1 ++
       Znth i rows1 nil :: skipn (S (Z.to_nat i)) rows1)%list).
    {
      apply (list_split_nth _ (Z.to_nat i) rows1 nil).
      rewrite Zlength_correct in Hrowslen.
      lia.
    }
    assert (Hsplit_rows1 :
      firstn (Z.to_nat (i + 1)) rows1 =
      (firstn (Z.to_nat i) rows1 ++ Znth i rows1 nil :: nil)%list).
    {
      rewrite Hsplit_rows0 at 1.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hlen_firstn : length (firstn (Z.to_nat i) rows1) = Z.to_nat i).
      {
        rewrite length_firstn.
        rewrite Zlength_correct in Hrowslen.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite length_firstn.
        lia.
      }
      rewrite Hlen_firstn.
      replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      simpl.
      reflexivity.
    }
    assert (Hrows_total_app :
      forall xs ys,
        rows_total_len_z_74 (xs ++ ys) =
        rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    {
      intros xs ys.
      induction xs as [| x xs IH]; simpl; lia.
    }
    rewrite Hprefix.
    unfold total_prefix_len_z_74.
    rewrite Hsplit_rows1.
    rewrite Hrows_total_app.
    simpl.
    lia.
  - destruct PreH7 as [Hrowslen [_ [_ Hrow]]].
    assert (Hk : 0 <= i < lst1_size_pre) by lia.
    specialize (Hrow i Hk).
    destruct Hrow as [Hroweq _].
    pose proof
      (CharPtrArray2.missing_i_merge_to_full
         lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    rewrite Hroweq in Hmerge.
    rewrite c_string_Zlength in Hmerge.
    change
      (CharPtrArray2.ElemArray.full row_ptr
         (Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))))
         (c_string (row_payload_z_74 (Znth i rows1 nil))))
      with
      (CharArray.full row_ptr
         (Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))))
         (c_string (row_payload_z_74 (Znth i rows1 nil)))) in Hmerge.
    rewrite c_string_Zlength in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  right.
  pre_process.
  destruct PreH4 as [[Hi_lo Hi_hi] Hprefix].
  subst num2.
  unfold total_prefix_state_74, total_prefix_len_z_74 in *.
  simpl in *.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  right.
  pre_process.
  destruct PreH8 as [Hrowslen [_ [_ Hrow]]].
  assert (Hk : 0 <= i < lst2_size_pre) by lia.
  specialize (Hrow i Hk).
  destruct Hrow as [Hroweq [_ _]].
  rewrite (Znth_indep rows2 i nil __default__List_Z) by lia.
  rewrite Hroweq.
  rewrite c_string_Zlength.
  cancel.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  right.
  pre_process.
  destruct PreH7 as [Hrowslen [_ [_ Hrow]]].
  assert (Hk : 0 <= i < lst2_size_pre) by lia.
  specialize (Hrow i Hk).
  destruct Hrow as [Hroweq [Hvalid Hbound]].
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof.
  right.
  pre_process.
  unfold row_len_z_74.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - destruct PreH8 as [Hrowslen [_ [_ Hrow]]].
    destruct PreH6 as [[Hi_lo Hi_hi] Hprefix].
    subst len.
    unfold total_prefix_state_74.
    split; [lia|].
    assert (Hsplit_rows0 :
      rows2 =
      (firstn (Z.to_nat i) rows2 ++
       Znth i rows2 nil :: skipn (S (Z.to_nat i)) rows2)%list).
    {
      apply (list_split_nth _ (Z.to_nat i) rows2 nil).
      rewrite Zlength_correct in Hrowslen.
      lia.
    }
    assert (Hsplit_rows1 :
      firstn (Z.to_nat (i + 1)) rows2 =
      (firstn (Z.to_nat i) rows2 ++ Znth i rows2 nil :: nil)%list).
    {
      rewrite Hsplit_rows0 at 1.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      assert (Hlen_firstn : length (firstn (Z.to_nat i) rows2) = Z.to_nat i).
      {
        rewrite length_firstn.
        rewrite Zlength_correct in Hrowslen.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite length_firstn.
        lia.
      }
      rewrite Hlen_firstn.
      replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
      simpl.
      reflexivity.
    }
    assert (Hrows_total_app :
      forall xs ys,
        rows_total_len_z_74 (xs ++ ys) =
        rows_total_len_z_74 xs + rows_total_len_z_74 ys).
    {
      intros xs ys.
      induction xs as [| x xs IH]; simpl; lia.
    }
    rewrite Hprefix.
    unfold total_prefix_len_z_74.
    rewrite Hsplit_rows1.
    rewrite Hrows_total_app.
    simpl.
    lia.
  - destruct PreH8 as [Hrowslen [_ [_ Hrow]]].
    assert (Hk : 0 <= i < lst2_size_pre) by lia.
    specialize (Hrow i Hk).
    destruct Hrow as [Hroweq _].
    pose proof
      (CharPtrArray2.missing_i_merge_to_full
         lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    rewrite Hroweq in Hmerge.
    rewrite c_string_Zlength in Hmerge.
    change
      (CharPtrArray2.ElemArray.full row_ptr
         (Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))))
         (c_string (row_payload_z_74 (Znth i rows2 nil))))
      with
      (CharArray.full row_ptr
         (Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))))
         (c_string (row_payload_z_74 (Znth i rows2 nil)))) in Hmerge.
    rewrite c_string_Zlength in Hmerge.
    sep_apply Hmerge; try lia.
    rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process.
  Left.
  Exists lst1_pre.
  Exists rows1.
  Exists lst1_size_pre.
  entailer!.
  - destruct PreH8 as [_ [Hsize _]].
    lia.
  - destruct PreH6 as [_ Hsum1].
    destruct PreH7 as [_ Hsum2].
    unfold problem_74_spec_z, problem_74_spec, problem_74_pre_z in *.
    left.
    split.
    + assert (Hi_eq : i = lst2_size_pre) by lia.
      destruct PreH8 as [Hrows1_len _].
      destruct PreH9 as [Hrows2_len _].
      assert (Hprefix1 :
        total_prefix_len_z_74 rows1 lst1_size_pre = rows_total_len_z_74 rows1).
      {
        unfold total_prefix_len_z_74.
        rewrite firstn_all2.
        reflexivity.
        rewrite Zlength_correct in Hrows1_len.
        lia.
      }
      assert (Hprefix2 :
        total_prefix_len_z_74 rows2 i = rows_total_len_z_74 rows2).
      {
        subst i.
        unfold total_prefix_len_z_74.
        rewrite firstn_all2.
        reflexivity.
        rewrite Zlength_correct in Hrows2_len.
        lia.
      }
      assert (Hstring_of_list_len :
        forall l, String.length (string_of_list_z_74 l) = length l).
      {
        intro l.
        induction l as [| a l IH]; simpl; congruence.
      }
      assert (Hsum_rows :
        forall rs,
          Z.of_nat
            (fold_left
               (fun acc s => acc + String.length s)
               (rows_to_strings_z_74 rs) 0) =
          rows_total_len_z_74 rs).
      {
        intro rs.
        induction rs as [| r rs IH]; simpl.
        - reflexivity.
        - rewrite Nat2Z.inj_add.
          unfold row_string_z_74, row_len_z_74.
          rewrite Hstring_of_list_len.
          rewrite Zlength_correct.
          rewrite IH.
          lia.
      }
      apply Nat2Z.inj_le.
      rewrite Hsum_rows, Hsum_rows.
      rewrite <- Hprefix1 in Hsum1.
      rewrite <- Hprefix2 in Hsum2.
      lia.
    + reflexivity.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process.
  Right.
  Exists lst2_pre.
  Exists rows2.
  Exists lst2_size_pre.
  entailer!.
  - destruct PreH9 as [_ [Hsize _]].
    lia.
  - destruct PreH6 as [_ Hsum1].
    destruct PreH7 as [_ Hsum2].
    unfold problem_74_spec_z, problem_74_spec, problem_74_pre_z in *.
    right.
    split.
    + assert (Hi_eq : i = lst2_size_pre) by lia.
      destruct PreH8 as [Hrows1_len _].
      destruct PreH9 as [Hrows2_len _].
      assert (Hprefix1 :
        total_prefix_len_z_74 rows1 lst1_size_pre = rows_total_len_z_74 rows1).
      {
        unfold total_prefix_len_z_74.
        rewrite firstn_all2.
        reflexivity.
        rewrite Zlength_correct in Hrows1_len.
        lia.
      }
      assert (Hprefix2 :
        total_prefix_len_z_74 rows2 i = rows_total_len_z_74 rows2).
      {
        subst i.
        unfold total_prefix_len_z_74.
        rewrite firstn_all2.
        reflexivity.
        rewrite Zlength_correct in Hrows2_len.
        lia.
      }
      assert (Hstring_of_list_len :
        forall l, String.length (string_of_list_z_74 l) = length l).
      {
        intro l.
        induction l as [| a l IH]; simpl; congruence.
      }
      assert (Hsum_rows :
        forall rs,
          Z.of_nat
            (fold_left
               (fun acc s => acc + String.length s)
               (rows_to_strings_z_74 rs) 0) =
          rows_total_len_z_74 rs).
      {
        intro rs.
        induction rs as [| r rs IH]; simpl.
        - reflexivity.
        - rewrite Nat2Z.inj_add.
          unfold row_string_z_74, row_len_z_74.
          rewrite Hstring_of_list_len.
          rewrite Zlength_correct.
          rewrite IH.
          lia.
      }
      apply Nat2Z.inj_lt.
      rewrite Hsum_rows, Hsum_rows.
      rewrite <- Hprefix1 in Hsum1.
      rewrite <- Hprefix2 in Hsum2.
      lia.
    + reflexivity.
Qed.
