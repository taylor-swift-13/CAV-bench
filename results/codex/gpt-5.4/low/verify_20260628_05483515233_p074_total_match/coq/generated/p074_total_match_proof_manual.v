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
From SimpleC.EE.CAV.verify_20260628_05483515233_p074_total_match Require Import p074_total_match_goal.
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
  - dump_pre_spatial.
    assert (Hrow_nonneg : 0 <= row_len_z_74 (Znth i rows1 nil)).
    { unfold row_len_z_74, string_length. apply Zlength_nonneg. }
    assert (Hprefix_nonneg :
      forall rows n, 0 <= rows_total_len_z_74 (firstn n rows)).
    {
      intros rows.
      induction rows as [|row rows0 IH]; intros [|n]; simpl.
      - lia.
      - lia.
      - lia.
      - pose proof (IH n) as Hrest.
        assert (0 <= row_len_z_74 row) by (unfold row_len_z_74, string_length; apply Zlength_nonneg).
        lia.
    }
    assert (Hrows_total_app :
      forall rowsa rowsb,
        rows_total_len_z_74 (rowsa ++ rowsb) =
        rows_total_len_z_74 rowsa + rows_total_len_z_74 rowsb).
    {
      intros rowsa rowsb.
      induction rowsa as [|row rowsa IH]; simpl; lia.
    }
    assert (Hrows_nonneg :
      forall rows, 0 <= rows_total_len_z_74 rows).
    {
      intros rows.
      induction rows as [|row rows0 IH]; simpl.
      - lia.
      - assert (0 <= row_len_z_74 row) by (unfold row_len_z_74, string_length; apply Zlength_nonneg).
        lia.
    }
    assert (Hprefix_le :
      forall rows n, rows_total_len_z_74 (firstn n rows) <= rows_total_len_z_74 rows).
    {
      intros rows n.
      rewrite <- (firstn_skipn n rows) at 2.
      rewrite Hrows_total_app.
      pose proof (Hrows_nonneg (skipn n rows)).
      lia.
    }
    destruct PreH9 as [HZlen [_ [Htotal _]]].
    destruct PreH13 as [[Hi0 HiZlen] Hnum1].
    assert (Hnat_lt : (Z.to_nat i < length rows1)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite HZlen.
      lia.
    }
    pose proof (@firstn_skipSn (list Z) nil (Z.to_nat i) rows1 Hnat_lt) as Hsplit.
    pose proof
      (Hrows_total_app
         (firstn (Z.to_nat i) rows1)
         (nth (Z.to_nat i) rows1 nil :: skipn (S (Z.to_nat i)) rows1)) as Happ.
    rewrite <- Hsplit in Happ.
    simpl in Happ.
    unfold Znth in PreH1.
    change (rows_total_len_z_74 (firstn (Z.to_nat i) rows1))
      with (total_prefix_len_z_74 rows1 i) in Happ.
    rewrite <- Hnum1 in Happ.
    unfold row_len_z_74 in Happ.
    rewrite <- PreH1 in Happ.
    change
      (rows_total_len_z_74
         match rows1 with
         | nil => nil
         | _ :: l => skipn (Z.to_nat i) l
         end)
      with (rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)) in Happ.
    pose proof (Hrows_nonneg (skipn (S (Z.to_nat i)) rows1)) as Hsuffix_nonneg.
    lia.
  - dump_pre_spatial.
    assert (0 <= retval).
    { rewrite PreH1. unfold row_len_z_74, string_length. apply Zlength_nonneg. }
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrows_total_app :
      forall rowsa rowsb,
        rows_total_len_z_74 (rowsa ++ rowsb) =
        rows_total_len_z_74 rowsa + rows_total_len_z_74 rowsb).
    {
      intros rowsa rowsb.
      induction rowsa as [|row rowsa IH]; simpl; lia.
    }
    assert (Hrows_nonneg :
      forall rows, 0 <= rows_total_len_z_74 rows).
    {
      intros rows.
      induction rows as [|row rows0 IH]; simpl.
      - lia.
      - assert (0 <= row_len_z_74 row) by (unfold row_len_z_74, string_length; apply Zlength_nonneg).
        lia.
    }
    destruct PreH10 as [HZlen [_ [Htotal _]]].
    destruct PreH13 as [[Hi0 HiZlen] Hnum2].
    assert (Hnat_lt : (Z.to_nat i < length rows2)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      rewrite HZlen.
      lia.
    }
    pose proof (@firstn_skipSn (list Z) nil (Z.to_nat i) rows2 Hnat_lt) as Hsplit.
    pose proof
      (Hrows_total_app
         (firstn (Z.to_nat i) rows2)
         (nth (Z.to_nat i) rows2 nil :: skipn (S (Z.to_nat i)) rows2)) as Happ.
    rewrite <- Hsplit in Happ.
    simpl in Happ.
    unfold Znth in PreH1.
    change (rows_total_len_z_74 (firstn (Z.to_nat i) rows2))
      with (total_prefix_len_z_74 rows2 i) in Happ.
    rewrite <- Hnum2 in Happ.
    unfold row_len_z_74 in Happ.
    rewrite <- PreH1 in Happ.
    change
      (rows_total_len_z_74
         match rows2 with
         | nil => nil
         | _ :: l => skipn (Z.to_nat i) l
         end)
      with (rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)) in Happ.
    pose proof (Hrows_nonneg (skipn (S (Z.to_nat i)) rows2)) as Hsuffix_nonneg.
    lia.
  - dump_pre_spatial.
    assert (0 <= retval).
    { rewrite PreH1. unfold row_len_z_74, string_length. apply Zlength_nonneg. }
    lia.
Qed.
