Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260628_11512421614_p074_total_match Require Import p074_total_match_goal.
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
  pre_process.
  split_pures.
  - assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + retval)).
    {
      destruct PreH8 as [Hlen [_ [_ _]]].
      destruct PreH11 as [[Hi0 Hile] Hnum].
      unfold total_prefix_state_74, total_prefix_len_z_74 in *.
      split.
      + rewrite Hlen in *. lia.
      + subst retval num1.
        replace (firstn (Z.to_nat (i + 1)) rows1) with (sublist 0 (i + 1) rows1) by reflexivity.
        replace (firstn (Z.to_nat i) rows1) with (sublist 0 i rows1) by reflexivity.
        assert (Hsnoc : sublist 0 (i + 1) rows1 = (sublist 0 i rows1 ++ Znth i rows1 nil :: nil)%list).
        {
          rewrite (sublist_split 0 (i + 1) i rows1).
          2: lia.
          2: rewrite Hlen; lia.
          rewrite (sublist_single nil i rows1) by (rewrite Hlen; lia).
          reflexivity.
        }
        rewrite Hsnoc.
        assert (Happ : forall l row,
          rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
        {
          induction l as [|a l IH]; intros row; simpl.
          - lia.
          - rewrite IH. lia.
        }
        rewrite Happ.
        reflexivity.
    }
    destruct PreH8 as [_ [_ [Htot _]]].
    destruct Hstep as [[_ Hk] Hsum].
    unfold total_prefix_len_z_74 in Hsum.
    replace (rows_total_len_z_74 (firstn (Z.to_nat (i + 1)) rows1))
      with (rows_total_len_z_74 (sublist 0 (i + 1) rows1)) in Hsum by reflexivity.
    assert (Hprefix_le :
      rows_total_len_z_74 (sublist 0 (i + 1) rows1) <= rows_total_len_z_74 rows1).
    {
      assert (Happ : forall l1 l2,
        rows_total_len_z_74 ((l1 ++ l2)%list) = (rows_total_len_z_74 l1 + rows_total_len_z_74 l2)%Z).
      {
        induction l1 as [|a l1 IH]; intros l2; simpl.
        - lia.
        - rewrite IH. lia.
      }
      assert (Hnonneg : forall rs, 0 <= rows_total_len_z_74 rs).
      {
        induction rs as [|row rs IH]; simpl.
        - lia.
        - unfold row_len_z_74.
          pose proof (string_length_nonneg (row_payload_z_74 row)).
          lia.
      }
      assert (Hsplit :
        rows1 = (sublist 0 (i + 1) rows1 ++ sublist (i + 1) (Zlength rows1) rows1)%list).
      {
        pose proof (sublist_split 0 (Zlength rows1) (i + 1) rows1) as Hsplit0.
        assert (0 <= 0 <= i + 1)%Z by lia.
        assert ((i + 1) <= Zlength rows1 <= Zlength rows1)%Z by lia.
        specialize (Hsplit0 H H0).
        rewrite (sublist_self rows1 (Zlength rows1)) in Hsplit0 by reflexivity.
        exact Hsplit0.
      }
      rewrite Hsplit at 2.
      rewrite Happ.
      pose proof (Hnonneg (sublist (i + 1) (Zlength rows1) rows1)) as Hsuffix.
      lia.
    }
    dump_pre_spatial.
    rewrite Hsum.
    destruct Htot as [_ Htot].
    eapply Z.le_trans.
    + apply Hprefix_le.
    + exact Htot.
  - dump_pre_spatial.
    assert (0 <= retval).
    {
      rewrite PreH1.
      apply string_length_nonneg.
    }
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + retval)).
    {
      destruct PreH9 as [Hlen [_ [_ _]]].
      destruct PreH12 as [[Hi0 Hile] Hnum].
      unfold total_prefix_state_74, total_prefix_len_z_74 in *.
      split.
      + rewrite Hlen in *. lia.
      + subst retval num2.
        replace (firstn (Z.to_nat (i + 1)) rows2) with (sublist 0 (i + 1) rows2) by reflexivity.
        replace (firstn (Z.to_nat i) rows2) with (sublist 0 i rows2) by reflexivity.
        assert (Hsnoc : sublist 0 (i + 1) rows2 = (sublist 0 i rows2 ++ Znth i rows2 nil :: nil)%list).
        {
          rewrite (sublist_split 0 (i + 1) i rows2).
          2: lia.
          2: rewrite Hlen; lia.
          rewrite (sublist_single nil i rows2) by (rewrite Hlen; lia).
          reflexivity.
        }
        rewrite Hsnoc.
        assert (Happ : forall l row,
          rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
        {
          induction l as [|a l IH]; intros row; simpl.
          - lia.
          - rewrite IH. lia.
        }
        rewrite Happ.
        reflexivity.
    }
    destruct PreH9 as [_ [_ [Htot _]]].
    destruct Hstep as [[_ Hk] Hsum].
    unfold total_prefix_len_z_74 in Hsum.
    replace (rows_total_len_z_74 (firstn (Z.to_nat (i + 1)) rows2))
      with (rows_total_len_z_74 (sublist 0 (i + 1) rows2)) in Hsum by reflexivity.
    assert (Hprefix_le :
      rows_total_len_z_74 (sublist 0 (i + 1) rows2) <= rows_total_len_z_74 rows2).
    {
      assert (Happ : forall l1 l2,
        rows_total_len_z_74 ((l1 ++ l2)%list) = (rows_total_len_z_74 l1 + rows_total_len_z_74 l2)%Z).
      {
        induction l1 as [|a l1 IH]; intros l2; simpl.
        - lia.
        - rewrite IH. lia.
      }
      assert (Hnonneg : forall rs, 0 <= rows_total_len_z_74 rs).
      {
        induction rs as [|row rs IH]; simpl.
        - lia.
        - unfold row_len_z_74.
          pose proof (string_length_nonneg (row_payload_z_74 row)).
          lia.
      }
      assert (Hsplit :
        rows2 = (sublist 0 (i + 1) rows2 ++ sublist (i + 1) (Zlength rows2) rows2)%list).
      {
        pose proof (sublist_split 0 (Zlength rows2) (i + 1) rows2) as Hsplit0.
        assert (0 <= 0 <= i + 1)%Z by lia.
        assert ((i + 1) <= Zlength rows2 <= Zlength rows2)%Z by lia.
        specialize (Hsplit0 H H0).
        rewrite (sublist_self rows2 (Zlength rows2)) in Hsplit0 by reflexivity.
        exact Hsplit0.
      }
      rewrite Hsplit at 2.
      rewrite Happ.
      pose proof (Hnonneg (sublist (i + 1) (Zlength rows2) rows2)) as Hsuffix.
      lia.
    }
    dump_pre_spatial.
    rewrite Hsum.
    destruct Htot as [_ Htot].
    eapply Z.le_trans.
    + apply Hprefix_le.
    + exact Htot.
  - dump_pre_spatial.
    assert (0 <= retval).
    {
      rewrite PreH1.
      apply string_length_nonneg.
    }
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold total_prefix_state_74, total_prefix_len_z_74.
  simpl.
  split.
  - split.
    + lia.
    + apply Zlength_nonneg.
  - reflexivity.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharPtrArray2.full_Zlength lst1_pre lst1_size_pre rows1).
  Intros.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    entailer!.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)).
    cancel.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  - destruct PreH3 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [Heq [_ _]].
    rewrite Heq at 1.
    unfold string_length.
    assert (Hzlen :
      Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))) =
      Zlength (row_payload_z_74 (Znth i rows1 nil)) + 1).
    {
      unfold c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hzlen.
    rewrite Heq at 2.
    cancel.
  - destruct PreH3 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [_ [_ Hlt]].
    exact Hlt.
  - destruct PreH3 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [_ [Hvalid _]].
    exact Hvalid.
  - destruct PreH3 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [Heq _].
    exact Heq.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite PreH1.
    apply string_length_nonneg.
  - assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + retval)).
    {
      destruct PreH8 as [Hlen [_ [_ _]]].
      destruct PreH11 as [[Hi0 Hile] Hnum].
      unfold total_prefix_state_74, total_prefix_len_z_74 in *.
      split.
      + rewrite Hlen in *. lia.
      + subst retval num1.
        replace (firstn (Z.to_nat (i + 1)) rows1) with (sublist 0 (i + 1) rows1) by reflexivity.
        replace (firstn (Z.to_nat i) rows1) with (sublist 0 i rows1) by reflexivity.
        assert (Hsnoc : sublist 0 (i + 1) rows1 = (sublist 0 i rows1 ++ Znth i rows1 nil :: nil)%list).
        {
          rewrite (sublist_split 0 (i + 1) i rows1).
          2: lia.
          2: rewrite Hlen; lia.
          rewrite (sublist_single nil i rows1) by (rewrite Hlen; lia).
          reflexivity.
        }
        rewrite Hsnoc.
        assert (Happ : forall l row,
          rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
        {
          induction l as [|a l IH]; intros row; simpl.
          - lia.
          - rewrite IH. lia.
        }
        rewrite Happ.
        reflexivity.
    }
    destruct PreH8 as [_ [_ [Htot _]]].
    destruct Hstep as [[_ Hk] Hsum].
    unfold total_prefix_len_z_74 in Hsum.
    replace (rows_total_len_z_74 (firstn (Z.to_nat (i + 1)) rows1))
      with (rows_total_len_z_74 (sublist 0 (i + 1) rows1)) in Hsum by reflexivity.
    assert (Hprefix_le :
      rows_total_len_z_74 (sublist 0 (i + 1) rows1) <= rows_total_len_z_74 rows1).
    {
      assert (Happ : forall l1 l2,
        rows_total_len_z_74 ((l1 ++ l2)%list) = (rows_total_len_z_74 l1 + rows_total_len_z_74 l2)%Z).
      {
        induction l1 as [|a l1 IH]; intros l2; simpl.
        - lia.
        - rewrite IH. lia.
      }
      assert (Hnonneg : forall rs, 0 <= rows_total_len_z_74 rs).
      {
        induction rs as [|row rs IH]; simpl.
        - lia.
        - unfold row_len_z_74.
          pose proof (string_length_nonneg (row_payload_z_74 row)).
          lia.
      }
      assert (Hsplit :
        rows1 = (sublist 0 (i + 1) rows1 ++ sublist (i + 1) (Zlength rows1) rows1)%list).
      {
        pose proof (sublist_split 0 (Zlength rows1) (i + 1) rows1) as Hsplit0.
        assert (0 <= 0 <= i + 1)%Z by lia.
        assert ((i + 1) <= Zlength rows1 <= Zlength rows1)%Z by lia.
        specialize (Hsplit0 H H0).
        rewrite (sublist_self rows1 (Zlength rows1)) in Hsplit0 by reflexivity.
        exact Hsplit0.
      }
      rewrite Hsplit at 2.
      rewrite Happ.
      pose proof (Hnonneg (sublist (i + 1) (Zlength rows1) rows1)) as Hsuffix.
      lia.
    }
    lia.
  - rewrite PreH1.
    unfold string_length in *.
    lia.
  - destruct PreH8 as [Hlen [_ [_ _]]].
    destruct PreH11 as [[Hi0 Hile] Hnum].
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    split.
    + rewrite Hlen in *. lia.
    + subst retval num1.
      replace (firstn (Z.to_nat (i + 1)) rows1) with (sublist 0 (i + 1) rows1) by reflexivity.
      replace (firstn (Z.to_nat i) rows1) with (sublist 0 i rows1) by reflexivity.
      assert (Hsnoc : sublist 0 (i + 1) rows1 = (sublist 0 i rows1 ++ Znth i rows1 nil :: nil)%list).
      {
        rewrite (sublist_split 0 (i + 1) i rows1).
        2: lia.
        2: rewrite Hlen; lia.
        rewrite (sublist_single nil i rows1) by (rewrite Hlen; lia).
        reflexivity.
      }
      rewrite Hsnoc.
      assert (Happ : forall l row,
        rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
      {
        induction l as [|a l IH]; intros row; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite Happ.
      reflexivity.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst1_pre i lst1_size_pre row_ptr rows1
      (c_string (row_payload_z_74 (Znth i rows1 nil)))) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))))
      (c_string (row_payload_z_74 (Znth i rows1 nil))))
      with (CharArray.full row_ptr
        (Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))))
        (c_string (row_payload_z_74 (Znth i rows1 nil)))) in Hmerge.
    assert (Hzlen :
      Zlength (c_string (row_payload_z_74 (Znth i rows1 nil))) =
      string_length (row_payload_z_74 (Znth i rows1 nil)) + 1).
    {
      unfold c_string, string_length.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hzlen in Hmerge.
    unfold store_string in *.
    sep_apply Hmerge; try lia.
    rewrite <- PreH5.
    rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  pre_process.
  split_pures.
  - unfold total_prefix_state_74, total_prefix_len_z_74.
    simpl.
    split; lia.
  - assert (i = lst1_size_pre) by lia.
    subst i.
    exact PreH7.
  - destruct PreH5 as [_ [Hsize _]].
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  pre_process.
  prop_apply (CharPtrArray2.full_Zlength lst2_pre lst2_size_pre rows2).
  Intros.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    entailer!.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil))
      with (CharArray.full row_ptr (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)).
    cancel.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  pre_process.
  entailer!.
  - destruct PreH4 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [Heq [_ _]].
    rewrite Heq at 1.
    unfold string_length.
    assert (Hzlen :
      Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))) =
      Zlength (row_payload_z_74 (Znth i rows2 nil)) + 1).
    {
      unfold c_string.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hzlen.
    rewrite Heq at 2.
    cancel.
  - destruct PreH4 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [_ [_ Hlt]].
    exact Hlt.
  - destruct PreH4 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [_ [Hvalid _]].
    exact Hvalid.
  - destruct PreH4 as [_ [_ [_ Hrows]]].
    destruct (Hrows i ltac:(lia)) as [Heq _].
    exact Heq.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite PreH1.
    apply string_length_nonneg.
  - assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + retval)).
    {
      destruct PreH9 as [Hlen [_ [_ _]]].
      destruct PreH12 as [[Hi0 Hile] Hnum].
      unfold total_prefix_state_74, total_prefix_len_z_74 in *.
      split.
      + rewrite Hlen in *. lia.
      + subst retval num2.
        replace (firstn (Z.to_nat (i + 1)) rows2) with (sublist 0 (i + 1) rows2) by reflexivity.
        replace (firstn (Z.to_nat i) rows2) with (sublist 0 i rows2) by reflexivity.
        assert (Hsnoc : sublist 0 (i + 1) rows2 = (sublist 0 i rows2 ++ Znth i rows2 nil :: nil)%list).
        {
          rewrite (sublist_split 0 (i + 1) i rows2).
          2: lia.
          2: rewrite Hlen; lia.
          rewrite (sublist_single nil i rows2) by (rewrite Hlen; lia).
          reflexivity.
        }
        rewrite Hsnoc.
        assert (Happ : forall l row,
          rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
        {
          induction l as [|a l IH]; intros row; simpl.
          - lia.
          - rewrite IH. lia.
        }
        rewrite Happ.
        reflexivity.
    }
    destruct PreH9 as [_ [_ [Htot _]]].
    destruct Hstep as [[_ Hk] Hsum].
    unfold total_prefix_len_z_74 in Hsum.
    replace (rows_total_len_z_74 (firstn (Z.to_nat (i + 1)) rows2))
      with (rows_total_len_z_74 (sublist 0 (i + 1) rows2)) in Hsum by reflexivity.
    assert (Hprefix_le :
      rows_total_len_z_74 (sublist 0 (i + 1) rows2) <= rows_total_len_z_74 rows2).
    {
      assert (Happ : forall l1 l2,
        rows_total_len_z_74 ((l1 ++ l2)%list) = (rows_total_len_z_74 l1 + rows_total_len_z_74 l2)%Z).
      {
        induction l1 as [|a l1 IH]; intros l2; simpl.
        - lia.
        - rewrite IH. lia.
      }
      assert (Hnonneg : forall rs, 0 <= rows_total_len_z_74 rs).
      {
        induction rs as [|row rs IH]; simpl.
        - lia.
        - unfold row_len_z_74.
          pose proof (string_length_nonneg (row_payload_z_74 row)).
          lia.
      }
      assert (Hsplit :
        rows2 = (sublist 0 (i + 1) rows2 ++ sublist (i + 1) (Zlength rows2) rows2)%list).
      {
        pose proof (sublist_split 0 (Zlength rows2) (i + 1) rows2) as Hsplit0.
        assert (0 <= 0 <= i + 1)%Z by lia.
        assert ((i + 1) <= Zlength rows2 <= Zlength rows2)%Z by lia.
        specialize (Hsplit0 H H0).
        rewrite (sublist_self rows2 (Zlength rows2)) in Hsplit0 by reflexivity.
        exact Hsplit0.
      }
      rewrite Hsplit at 2.
      rewrite Happ.
      pose proof (Hnonneg (sublist (i + 1) (Zlength rows2) rows2)) as Hsuffix.
      lia.
    }
    lia.
  - rewrite PreH1.
    unfold string_length in *.
    lia.
  - destruct PreH9 as [Hlen [_ [_ _]]].
    destruct PreH12 as [[Hi0 Hile] Hnum].
    unfold total_prefix_state_74, total_prefix_len_z_74 in *.
    split.
    + rewrite Hlen in *. lia.
    + subst retval num2.
      replace (firstn (Z.to_nat (i + 1)) rows2) with (sublist 0 (i + 1) rows2) by reflexivity.
      replace (firstn (Z.to_nat i) rows2) with (sublist 0 i rows2) by reflexivity.
      assert (Hsnoc : sublist 0 (i + 1) rows2 = (sublist 0 i rows2 ++ Znth i rows2 nil :: nil)%list).
      {
        rewrite (sublist_split 0 (i + 1) i rows2).
        2: lia.
        2: rewrite Hlen; lia.
        rewrite (sublist_single nil i rows2) by (rewrite Hlen; lia).
        reflexivity.
      }
      rewrite Hsnoc.
      assert (Happ : forall l row,
        rows_total_len_z_74 ((l ++ row :: nil)%list) = (rows_total_len_z_74 l + row_len_z_74 row)%Z).
      {
        induction l as [|a l IH]; intros row; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite Happ.
      reflexivity.
  - pose proof (CharPtrArray2.missing_i_merge_to_full
      lst2_pre i lst2_size_pre row_ptr rows2
      (c_string (row_payload_z_74 (Znth i rows2 nil)))) as Hmerge.
    unfold StorePtrAsElement.storeA in Hmerge.
    rewrite sizeof_ptr in Hmerge.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))))
      (c_string (row_payload_z_74 (Znth i rows2 nil))))
      with (CharArray.full row_ptr
        (Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))))
        (c_string (row_payload_z_74 (Znth i rows2 nil)))) in Hmerge.
    assert (Hzlen :
      Zlength (c_string (row_payload_z_74 (Znth i rows2 nil))) =
      string_length (row_payload_z_74 (Znth i rows2 nil)) + 1).
    {
      unfold c_string, string_length.
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    }
    rewrite Hzlen in Hmerge.
    unfold store_string in *.
    sep_apply Hmerge; try lia.
    rewrite <- PreH5.
    rewrite replace_Znth_Znth by lia.
    cancel.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  pre_process.
  left.
  Exists lst1_pre, rows1, lst1_size_pre.
  entailer!.
  - destruct PreH6 as [_ [Hsize _]].
    lia.
  - unfold problem_74_spec_z, problem_74_spec.
    left.
    split.
    + assert (Hi : i = lst2_size_pre) by lia.
      subst i.
      assert (Hnum1 :
        num1 = rows_total_len_z_74 rows1).
      {
        destruct PreH6 as [Hlen1 [_ _]].
        destruct PreH9 as [_ Hnum1].
        unfold total_prefix_state_74, total_prefix_len_z_74 in Hnum1.
        replace (firstn (Z.to_nat lst1_size_pre) rows1) with (sublist 0 lst1_size_pre rows1) in Hnum1 by reflexivity.
        rewrite (sublist_self rows1 lst1_size_pre) in Hnum1 by exact Hlen1.
        exact Hnum1.
      }
      assert (Hnum2 :
        num2 = rows_total_len_z_74 rows2).
      {
        destruct PreH7 as [Hlen2 [_ _]].
        destruct PreH10 as [_ Hnum2].
        unfold total_prefix_state_74, total_prefix_len_z_74 in Hnum2.
        replace (firstn (Z.to_nat lst2_size_pre) rows2) with (sublist 0 lst2_size_pre rows2) in Hnum2 by reflexivity.
        rewrite (sublist_self rows2 lst2_size_pre) in Hnum2 by exact Hlen2.
        exact Hnum2.
      }
      assert (Hrow_len :
        forall row,
          String.length (row_string_z_74 row) = length (row_payload_z_74 row)).
      {
        intros row.
        unfold row_string_z_74.
        induction (row_payload_z_74 row) as [|x xs IH]; simpl; auto.
      }
      assert (Hsum_rows :
        forall rs acc,
          fold_left (fun acc s => acc + String.length s)%nat (rows_to_strings_z_74 rs) acc =
          (acc + Z.to_nat (rows_total_len_z_74 rs))%nat).
      {
        induction rs as [|row rs IH]; intros acc; simpl.
        - reflexivity.
        - rewrite IH.
          rewrite Hrow_len.
          unfold row_len_z_74, string_length.
          rewrite Zlength_correct.
          lia.
      }
      rewrite (Hsum_rows rows1 0%nat).
      rewrite (Hsum_rows rows2 0%nat).
      rewrite Hnum1, Hnum2.
      apply Z2Nat.inj_le; lia.
    + reflexivity.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  pre_process.
  right.
  Exists lst2_pre, rows2, lst2_size_pre.
  entailer!.
  - destruct PreH7 as [_ [Hsize _]].
    lia.
  - unfold problem_74_spec_z, problem_74_spec.
    right.
    split.
    + assert (Hi : i = lst2_size_pre) by lia.
      subst i.
      assert (Hnum1 :
        num1 = rows_total_len_z_74 rows1).
      {
        destruct PreH6 as [Hlen1 [_ _]].
        destruct PreH9 as [_ Hnum1].
        unfold total_prefix_state_74, total_prefix_len_z_74 in Hnum1.
        replace (firstn (Z.to_nat lst1_size_pre) rows1) with (sublist 0 lst1_size_pre rows1) in Hnum1 by reflexivity.
        rewrite (sublist_self rows1 lst1_size_pre) in Hnum1 by exact Hlen1.
        exact Hnum1.
      }
      assert (Hnum2 :
        num2 = rows_total_len_z_74 rows2).
      {
        destruct PreH7 as [Hlen2 [_ _]].
        destruct PreH10 as [_ Hnum2].
        unfold total_prefix_state_74, total_prefix_len_z_74 in Hnum2.
        replace (firstn (Z.to_nat lst2_size_pre) rows2) with (sublist 0 lst2_size_pre rows2) in Hnum2 by reflexivity.
        rewrite (sublist_self rows2 lst2_size_pre) in Hnum2 by exact Hlen2.
        exact Hnum2.
      }
      assert (Hrow_len :
        forall row,
          String.length (row_string_z_74 row) = length (row_payload_z_74 row)).
      {
        intros row.
        unfold row_string_z_74.
        induction (row_payload_z_74 row) as [|x xs IH]; simpl; auto.
      }
      assert (Hsum_rows :
        forall rs acc,
          fold_left (fun acc s => acc + String.length s)%nat (rows_to_strings_z_74 rs) acc =
          (acc + Z.to_nat (rows_total_len_z_74 rs))%nat).
      {
        induction rs as [|row rs IH]; intros acc; simpl.
        - reflexivity.
        - rewrite IH.
          rewrite Hrow_len.
          unfold row_len_z_74, string_length.
          rewrite Zlength_correct.
          lia.
      }
      rewrite (Hsum_rows rows1 0%nat).
      rewrite (Hsum_rows rows2 0%nat).
      rewrite Hnum1, Hnum2.
      change (Z.to_nat num2 < Z.to_nat num1)%nat.
      apply Z2Nat.inj_lt; lia.
    + reflexivity.
Qed.
