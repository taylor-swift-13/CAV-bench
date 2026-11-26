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
From SimpleC.EE.CAV.verify_20260710_01324532732_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260710_01324532732_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  destruct PreH5 as [Hrows1_len _].
  unfold total_prefix_state_74, total_prefix_len_z_74.
  simpl.
  rewrite Hrows1_len.
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst1_pre i lst1_size_pre rows1).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
        (Znth i rows1 nil)).
    pose proof PreH9 as Hwf1.
    destruct PreH9 as [_ [_ [_ Hrowwf]]].
    pose proof (Hrowwf i ltac:(lia)) as Hrow.
    destruct Hrow as [Hrow_eq [Hvalid Hbound]].
    entailer!.
    set (payload := row_payload_z_74 (Znth i rows1 nil)) in *.
    assert (Hpayload : row_payload_z_74 (c_string payload) = payload).
    {
      unfold row_payload_z_74, c_string.
      rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      simpl.
      assert (Hnlen : Z.to_nat (Zlength payload + 1 - 1) = length payload).
      { rewrite Zlength_correct. lia. }
      rewrite Hnlen.
      rewrite firstn_app.
      replace ((length payload - length payload)%nat) with 0%nat by lia.
      simpl.
      replace (firstn (length payload) payload) with payload.
      2:{ symmetry. apply firstn_all. }
      rewrite app_nil_r.
      reflexivity.
    }
    rewrite Hrow_eq.
    unfold row_len_z_74, string_length.
    rewrite Hpayload.
    unfold c_string.
    rewrite Zlength_app.
    rewrite Zlength_cons.
    rewrite Zlength_nil.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof.
  pre_process_default; try entailer!.
  change (store_string row_ptr (row_payload_z_74 (Znth i rows1 nil))) with
    (CharArray.full row_ptr (row_len_z_74 (Znth i rows1 nil) + 1)
      (c_string (row_payload_z_74 (Znth i rows1 nil)))).
  rewrite <- PreH13.
  rewrite <- PreH12.
  cancel.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  pre_process_default; try entailer!.
  - match goal with
    | Hret : retval = string_length (row_payload_z_74 (Znth i rows1 nil)),
      Hbound : row_len_z_74 (Znth i rows1 nil) < INT_MAX |- _ =>
        unfold row_len_z_74 in Hbound;
        rewrite Hret;
        exact Hbound
    end.
  - match goal with
    | Hret : retval = string_length (row_payload_z_74 (Znth i rows1 nil)) |- _ =>
        rewrite Hret;
        apply string_length_nonneg
    end.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  pre_process_default.
  change (store_string row_ptr (row_payload_z_74 (Znth i rows1 nil))) with
    (CharArray.full row_ptr (row_len_z_74 (Znth i rows1 nil) + 1)
      (c_string (row_payload_z_74 (Znth i rows1 nil)))).
  rewrite <- PreH14.
  rewrite <- PreH13.
  rewrite sizeof_ptr.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst1_pre i lst1_size_pre row_ptr rows1 (Znth i rows1 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows1 nil)) (Znth i rows1 nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows1 nil))
      (Znth i rows1 nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  - pose proof PreH9 as Hwf1.
    destruct PreH9 as [Hrows1_len [_ [Htotal _]]].
    destruct PreH12 as [[_ Hi_le] Hprefix].
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows1 (i + 1) =
      total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 nil)).
    {
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows1_len.
      lia.
    }
    rewrite PreH6.
    unfold total_prefix_state_74.
    split.
    + rewrite Hrows1_len.
      lia.
    + rewrite Hprefix.
      rewrite Hstep.
      lia.
  - pose proof PreH9 as Hwf1.
    destruct PreH9 as [_ [_ [Htotal _]]].
    destruct PreH12 as [_ Hprefix].
    assert (Hprefix_le_nat :
      forall rs n, rows_total_len_z_74 (firstn n rs) <= rows_total_len_z_74 rs).
    {
      induction rs as [|row rs IH]; intros [|m]; simpl; try lia.
      - specialize (IH 0%nat). simpl in IH.
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
      - specialize (IH m).
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
    }
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows1 (i + 1) =
      total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 nil)).
    {
      destruct Hwf1 as [Hrows1_len _].
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows1_len.
      lia.
    }
    assert (Hnext :
      num1 + len = total_prefix_len_z_74 rows1 (i + 1)).
    {
      rewrite PreH6.
      rewrite Hprefix.
      rewrite Hstep.
      lia.
    }
    assert (Hpref_le :
      total_prefix_len_z_74 rows1 (i + 1) <= rows_total_len_z_74 rows1).
    {
      unfold total_prefix_len_z_74.
      apply Hprefix_le_nat.
    }
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof.
  pre_process_default; try entailer!.
  pose proof PreH9 as Hwf1.
  destruct PreH9 as [Hrows1_len _].
  destruct PreH12 as [[Hi0 Hi_le] Hprefix].
  unfold total_prefix_state_74 in *.
  rewrite Hrows1_len in *.
  assert (i = lst1_size_pre) by lia.
  subst i.
  split; [lia | exact Hprefix].
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  pre_process_default; try entailer!.
  - pose proof PreH7 as Hwf2.
    destruct Hwf2 as [Hrows2_len [Hbounds _]].
    unfold total_prefix_state_74, total_prefix_len_z_74.
    simpl.
    rewrite PreH3.
    rewrite Hrows2_len.
    split; lia.
  - pose proof PreH7 as Hwf2.
    destruct Hwf2 as [_ [Hbounds _]].
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i lst2_pre i lst2_size_pre rows2).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
        (Znth i rows2 nil)).
    pose proof PreH11 as Hwf2.
    destruct PreH11 as [_ [_ [_ Hrowwf]]].
    pose proof (Hrowwf i ltac:(lia)) as Hrow.
    destruct Hrow as [Hrow_eq [Hvalid Hbound]].
    entailer!.
    set (payload := row_payload_z_74 (Znth i rows2 nil)) in *.
    assert (Hpayload : row_payload_z_74 (c_string payload) = payload).
    {
      unfold row_payload_z_74, c_string.
      rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      simpl.
      assert (Hnlen : Z.to_nat (Zlength payload + 1 - 1) = length payload).
      { rewrite Zlength_correct. lia. }
      rewrite Hnlen.
      rewrite firstn_app.
      replace ((length payload - length payload)%nat) with 0%nat by lia.
      simpl.
      replace (firstn (length payload) payload) with payload.
      2:{ symmetry. apply firstn_all. }
      rewrite app_nil_r.
      reflexivity.
    }
    rewrite Hrow_eq.
    unfold row_len_z_74, string_length.
    rewrite Hpayload.
    unfold c_string.
    rewrite Zlength_app.
    rewrite Zlength_cons.
    rewrite Zlength_nil.
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Proof.
  pre_process_default; try entailer!.
  change (store_string row_ptr (row_payload_z_74 (Znth i rows2 nil))) with
    (CharArray.full row_ptr (row_len_z_74 (Znth i rows2 nil) + 1)
      (c_string (row_payload_z_74 (Znth i rows2 nil)))).
  rewrite <- PreH15.
  rewrite <- PreH14.
  cancel.
Qed.

Lemma proof_of_total_match_entail_wit_11 : total_match_entail_wit_11.
Proof.
  pre_process_default; try entailer!.
  - match goal with
    | Hret : retval = string_length (row_payload_z_74 (Znth i rows2 nil)),
      Hbound : row_len_z_74 (Znth i rows2 nil) < INT_MAX |- _ =>
        unfold row_len_z_74 in Hbound;
        rewrite Hret;
        exact Hbound
    end.
  - match goal with
    | Hret : retval = string_length (row_payload_z_74 (Znth i rows2 nil)) |- _ =>
        rewrite Hret;
        apply string_length_nonneg
    end.
Qed.

Lemma proof_of_total_match_entail_wit_12 : total_match_entail_wit_12.
Proof.
  pre_process_default.
  change (store_string row_ptr (row_payload_z_74 (Znth i rows2 nil))) with
    (CharArray.full row_ptr (row_len_z_74 (Znth i rows2 nil) + 1)
      (c_string (row_payload_z_74 (Znth i rows2 nil)))).
  rewrite <- PreH16.
  rewrite <- PreH15.
  rewrite sizeof_ptr.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    lst2_pre i lst2_size_pre row_ptr rows2 (Znth i rows2 nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i rows2 nil)) (Znth i rows2 nil)) with
    (CharArray.full row_ptr (Zlength (Znth i rows2 nil))
      (Znth i rows2 nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  - pose proof PreH11 as Hwf2.
    destruct PreH11 as [Hrows2_len [_ [Htotal _]]].
    destruct PreH14 as [[_ Hi_le] Hprefix].
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows2 (i + 1) =
      total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 nil)).
    {
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows2_len.
      lia.
    }
    rewrite PreH7.
    unfold total_prefix_state_74.
    split.
    + rewrite Hrows2_len.
      lia.
    + rewrite Hprefix.
      rewrite Hstep.
      lia.
  - pose proof PreH11 as Hwf2.
    destruct PreH11 as [_ [_ [Htotal _]]].
    destruct PreH14 as [_ Hprefix].
    assert (Hprefix_le_nat :
      forall rs n, rows_total_len_z_74 (firstn n rs) <= rows_total_len_z_74 rs).
    {
      induction rs as [|row rs IH]; intros [|m]; simpl; try lia.
      - specialize (IH 0%nat). simpl in IH.
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
      - specialize (IH m).
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
    }
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows2 (i + 1) =
      total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 nil)).
    {
      destruct Hwf2 as [Hrows2_len _].
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows2_len.
      lia.
    }
    assert (Hnext :
      num2 + len = total_prefix_len_z_74 rows2 (i + 1)).
    {
      rewrite PreH7.
      rewrite Hprefix.
      rewrite Hstep.
      lia.
    }
    assert (Hpref_le :
      total_prefix_len_z_74 rows2 (i + 1) <= rows_total_len_z_74 rows2).
    {
      unfold total_prefix_len_z_74.
      apply Hprefix_le_nat.
    }
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_14 : total_match_entail_wit_14.
Proof.
  pre_process_default; try entailer!.
  pose proof PreH11 as Hwf2.
  destruct PreH11 as [Hrows2_len _].
  destruct PreH14 as [[Hi0 Hi_le] Hprefix].
  unfold total_prefix_state_74 in *.
  rewrite Hrows2_len in *.
  assert (i = lst2_size_pre) by lia.
  subst i.
  split; [lia | exact Hprefix].
Qed.

Lemma proof_of_total_match_partial_solve_wit_1_pure : total_match_partial_solve_wit_1_pure.
Proof.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Proof.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  pre_process_default; try entailer!.
  - pose proof PreH9 as Hwf1.
    destruct PreH9 as [_ [_ [Htotal _]]].
    destruct PreH12 as [_ Hprefix].
    assert (Hprefix_le_nat :
      forall rs n, rows_total_len_z_74 (firstn n rs) <= rows_total_len_z_74 rs).
    {
      induction rs as [|row rs IH]; intros [|m]; simpl; try lia.
      - specialize (IH 0%nat). simpl in IH.
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
      - specialize (IH m).
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
    }
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows1 (i + 1) =
      total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 nil)).
    {
      destruct Hwf1 as [Hrows1_len _].
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows1_len.
      lia.
    }
    assert (Hnext :
      num1 + len = total_prefix_len_z_74 rows1 (i + 1)).
    {
      rewrite PreH6.
      rewrite Hprefix.
      rewrite Hstep.
      lia.
    }
    assert (Hpref_le :
      total_prefix_len_z_74 rows1 (i + 1) <= rows_total_len_z_74 rows1).
    {
      unfold total_prefix_len_z_74.
      apply Hprefix_le_nat.
    }
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  pre_process_default; try entailer!.
  - pose proof PreH11 as Hwf2.
    destruct PreH11 as [_ [_ [Htotal _]]].
    destruct PreH14 as [_ Hprefix].
    assert (Hprefix_le_nat :
      forall rs n, rows_total_len_z_74 (firstn n rs) <= rows_total_len_z_74 rs).
    {
      induction rs as [|row rs IH]; intros [|m]; simpl; try lia.
      - specialize (IH 0%nat). simpl in IH.
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
      - specialize (IH m).
        assert (0 <= row_len_z_74 row).
        { unfold row_len_z_74. apply string_length_nonneg. }
        lia.
    }
    assert (Hstep_nat :
      forall rs n,
        (n < length rs)%nat ->
        rows_total_len_z_74 (firstn (S n) rs) =
        rows_total_len_z_74 (firstn n rs) + row_len_z_74 (nth n rs nil)).
    {
      induction rs as [|row rs IH]; intros [|n] Hlt; simpl in *.
      - lia.
      - lia.
      - lia.
      - rewrite IH by lia.
        lia.
    }
    assert (Hstep :
      total_prefix_len_z_74 rows2 (i + 1) =
      total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 nil)).
    {
      destruct Hwf2 as [Hrows2_len _].
      unfold total_prefix_len_z_74, Znth.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep_nat.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite Hrows2_len.
      lia.
    }
    assert (Hnext :
      num2 + len = total_prefix_len_z_74 rows2 (i + 1)).
    {
      rewrite PreH7.
      rewrite Hprefix.
      rewrite Hstep.
      lia.
    }
    assert (Hpref_le :
      total_prefix_len_z_74 rows2 (i + 1) <= rows_total_len_z_74 rows2).
    {
      unfold total_prefix_len_z_74.
      apply Hprefix_le_nat.
    }
    lia.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  left.
  pre_process.
  exists lst1_pre.
  exists rows1.
  exists lst1_size_pre.
  cbv [andp exp coq_prop].
  split.
  - pose proof PreH9 as Hwf1.
    destruct PreH9 as [_ [Hsize _]].
    repeat split; try reflexivity; try exact PreH2; try lia.
    assert (Hstring_len : forall l,
      Z.of_nat (String.length (string_of_list_z_74 l)) = string_length l).
    {
      intros l.
      induction l as [|c l IH]; simpl.
      - unfold string_length.
        rewrite Zlength_nil.
        reflexivity.
      - unfold string_length in *.
        rewrite Zlength_cons.
        lia.
    }
    assert (Hrows_sum : forall rs acc,
      Z.of_nat acc + rows_total_len_z_74 rs =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rs) acc)).
    {
      intros rs.
      induction rs as [|row rs IH]; intros acc; simpl.
      - lia.
      - rewrite <- IH with (acc := (acc + String.length (row_string_z_74 row))%nat).
        assert (Hrow_string_len :
          Z.of_nat (String.length (row_string_z_74 row)) = row_len_z_74 row).
        {
          unfold row_string_z_74, row_len_z_74.
          apply Hstring_len.
        }
        rewrite Nat2Z.inj_add.
        rewrite Hrow_string_len.
        lia.
    }
    destruct Hwf1 as [Hrows1_len _].
    destruct PreH10 as [Hrows2_len _].
    destruct PreH12 as [_ Hnum1].
    destruct PreH13 as [_ Hnum2].
    assert (Hsum1 :
      num1 =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rows1) 0%nat)).
    {
      rewrite Hnum1.
      unfold total_prefix_len_z_74.
      rewrite firstn_all2.
      2:{
        apply Nat2Z.inj_le.
        rewrite <- Zlength_correct.
        rewrite Hrows1_len.
        lia.
      }
      specialize (Hrows_sum rows1 0%nat).
      simpl in Hrows_sum.
      lia.
    }
    assert (Hsum2 :
      num2 =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rows2) 0%nat)).
    {
      rewrite Hnum2.
      unfold total_prefix_len_z_74.
      rewrite firstn_all2.
      2:{
        apply Nat2Z.inj_le.
        rewrite <- Zlength_correct.
        rewrite Hrows2_len.
        lia.
      }
      specialize (Hrows_sum rows2 0%nat).
      simpl in Hrows_sum.
      lia.
    }
    unfold problem_74_spec_z, problem_74_spec.
    left.
    split.
    + apply Nat2Z.inj_le.
      rewrite <- Hsum1.
      rewrite <- Hsum2.
      exact PreH1.
    + reflexivity.
  - exact H.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  right.
  pre_process.
  exists lst2_pre.
  exists rows2.
  exists lst2_size_pre.
  cbv [andp exp coq_prop].
  split.
  - pose proof PreH10 as Hwf2.
    destruct PreH10 as [_ [Hsize _]].
    repeat split; try reflexivity; try exact PreH2; try lia.
    assert (Hstring_len : forall l,
      Z.of_nat (String.length (string_of_list_z_74 l)) = string_length l).
    {
      intros l.
      induction l as [|c l IH]; simpl.
      - unfold string_length.
        rewrite Zlength_nil.
        reflexivity.
      - unfold string_length in *.
        rewrite Zlength_cons.
        lia.
    }
    assert (Hrows_sum : forall rs acc,
      Z.of_nat acc + rows_total_len_z_74 rs =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rs) acc)).
    {
      intros rs.
      induction rs as [|row rs IH]; intros acc; simpl.
      - lia.
      - rewrite <- IH with (acc := (acc + String.length (row_string_z_74 row))%nat).
        assert (Hrow_string_len :
          Z.of_nat (String.length (row_string_z_74 row)) = row_len_z_74 row).
        {
          unfold row_string_z_74, row_len_z_74.
          apply Hstring_len.
        }
        rewrite Nat2Z.inj_add.
        rewrite Hrow_string_len.
        lia.
    }
    destruct PreH9 as [Hrows1_len _].
    destruct Hwf2 as [Hrows2_len _].
    destruct PreH12 as [_ Hnum1].
    destruct PreH13 as [_ Hnum2].
    assert (Hsum1 :
      num1 =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rows1) 0%nat)).
    {
      rewrite Hnum1.
      unfold total_prefix_len_z_74.
      rewrite firstn_all2.
      2:{
        apply Nat2Z.inj_le.
        rewrite <- Zlength_correct.
        rewrite Hrows1_len.
        lia.
      }
      specialize (Hrows_sum rows1 0%nat).
      simpl in Hrows_sum.
      lia.
    }
    assert (Hsum2 :
      num2 =
      Z.of_nat
        (fold_left (fun acc s => (acc + String.length s)%nat)
          (rows_to_strings_z_74 rows2) 0%nat)).
    {
      rewrite Hnum2.
      unfold total_prefix_len_z_74.
      rewrite firstn_all2.
      2:{
        apply Nat2Z.inj_le.
        rewrite <- Zlength_correct.
        rewrite Hrows2_len.
        lia.
      }
      specialize (Hrows_sum rows2 0%nat).
      simpl in Hrows_sum.
      lia.
    }
    unfold problem_74_spec_z, problem_74_spec.
    right.
    split.
    + apply Nat2Z.inj_lt.
      rewrite <- Hsum2.
      rewrite <- Hsum1.
      lia.
    + reflexivity.
  - exact H.
Qed.
