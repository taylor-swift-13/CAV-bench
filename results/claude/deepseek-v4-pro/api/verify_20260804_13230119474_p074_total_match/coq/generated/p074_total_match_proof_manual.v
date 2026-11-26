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
From SimpleC.EE.CAV.verify_20260804_13230119474_p074_total_match Require Import p074_total_match_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
From ListLib Require Import Base.Positional.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  unfold total_match_safety_wit_6.
  left.
  intros.
  destruct PreH6 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
  destruct PreH9 as (Hirange & Hnum1).
  split.
  - (* num1 + retval <= INT_MAX *)
    rewrite Hnum1.
    unfold total_prefix_len_z_74.
    subst retval.
    unfold row_len_z_74.
    assert (Hlen_eq : Zlength rows1 = lst1_size_pre) by lia.
    assert (Hi_lt : (Z.to_nat i < Datatypes.length rows1)%nat).
    { rewrite Zlength_correct in Hlen_eq.
      assert (Htmp : i < Z.of_nat (Datatypes.length rows1)) by lia.
      apply (Z2Nat.inj_lt i (Z.of_nat (Datatypes.length rows1)) PreH3) in Htmp; [|lia].
      rewrite Nat2Z.id in Htmp.
      exact Htmp. }
    assert (Hsum_bound : rows_total_len_z_74 (firstn (Z.to_nat i) rows1) + string_length (row_payload_z_74 (Znth i rows1 nil)) <= rows_total_len_z_74 rows1).
    { remember (Z.to_nat i) as n.
      clear Heqn.
      revert rows1 Hi_lt.
      induction n as [|n' IH]; intros rows1 Hi_lt.
      - simpl.
        destruct rows1 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (0 <= string_length (row_payload_z_74 row)).
        { apply string_length_nonneg. }
        assert (0 <= rows_total_len_z_74 rest).
        { induction rest as [|r rs IHs]; simpl; [lia|].
          assert (0 <= string_length (row_payload_z_74 r)) by apply string_length_nonneg. lia. }
        lia.
      - destruct rows1 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (Hn'_lt : n' < Datatypes.length rest) by (simpl in Hi_lt; lia).
        specialize (IH rest Hn'_lt).
        assert (0 <= string_length (row_payload_z_74 row)) by apply string_length_nonneg.
        lia. }
    destruct Htotal1 as [Hlow Hhigh].
    apply Z.le_trans with (m := rows_total_len_z_74 rows1); [assumption | assumption].
  - (* INT_MIN <= num1 + retval *)
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  unfold total_match_safety_wit_9.
  left.
  intros.
  destruct PreH6 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
  destruct PreH9 as (Hirange & Hnum2).
  split.
  - (* num2 + retval <= INT_MAX *)
    rewrite Hnum2.
    unfold total_prefix_len_z_74.
    subst retval.
    unfold row_len_z_74.
    assert (Hlen_eq : Zlength rows2 = lst2_size_pre) by lia.
    assert (Hi_lt : Z.to_nat i < Datatypes.length rows2).
    { rewrite Hlen_eq in PreH4. rewrite Zlength_correct in PreH4.
      apply Nat2Z.inj_lt. rewrite Nat2Z.id. rewrite Z2Nat.id; lia. }
    assert (Hsum_bound : rows_total_len_z_74 (firstn (Z.to_nat i) rows2) + string_length (row_payload_z_74 (Znth i rows2 nil)) <= rows_total_len_z_74 rows2).
    { remember (Z.to_nat i) as n.
      clear Heqn.
      revert rows2 Hi_lt.
      induction n as [|n' IH]; intros rows2 Hi_lt.
      - simpl.
        destruct rows2 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (0 <= string_length (row_payload_z_74 row)) by apply string_length_nonneg.
        assert (0 <= rows_total_len_z_74 rest).
        { induction rest as [|r rs IHs]; simpl; [lia|].
          assert (0 <= string_length (row_payload_z_74 r)) by apply string_length_nonneg. lia. }
        lia.
      - destruct rows2 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (Hn'_lt : n' < Datatypes.length rest) by (simpl in Hi_lt; lia).
        specialize (IH rest Hn'_lt).
        assert (0 <= string_length (row_payload_z_74 row)) by apply string_length_nonneg.
        lia. }
    destruct Htotal1 as [Hlow Hhigh].
    apply Z.le_trans with (m := rows_total_len_z_74 rows2); [assumption | assumption].
  - (* INT_MIN <= num2 + retval *)
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  unfold total_match_entail_wit_1.
  right.
  intros.
  unfold total_prefix_state_74.
  split.
  - split; [lia|].
    destruct PreH5 as (Hlen1 & _).
    rewrite Hlen1.
    apply Zlength_nonneg.
  - unfold total_prefix_len_z_74.
    simpl. reflexivity.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof.
  unfold total_match_entail_wit_2.
  left.
  intros.
  exists row_ptr_2.
  sep cancel.
  - sep pure.
    split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]].
    + lia.
    + lia.
    + lia.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + destruct PreH10 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      edestruct Hforall1 as (Hrow & Hvalid & Hlen).
      { split; [lia| lia]. }
      assumption.
    + destruct PreH10 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      edestruct Hforall1 as (Hrow & Hvalid & Hlen).
      { split; [lia| lia]. }
      rewrite Hlen.
      lia.
  - sep cancel.
    + sep cancel.
    + sep cancel.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof.
  unfold total_match_entail_wit_4.
  right.
  intros.
  unfold total_prefix_state_74.
  split.
  - split.
    + destruct PreH9 as (Hirange & Hnum1).
      split; [lia|].
      destruct PreH6 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      rewrite Hlen1.
      destruct Hirange as [Hlo Hhi].
      split; [lia| assumption].
    + rewrite PreH1.
      unfold total_prefix_len_z_74.
      destruct PreH9 as (Hirange & Hnum1).
      rewrite Hnum1.
      unfold row_len_z_74.
      assert (Hlen_eq : Zlength rows1 = lst1_size_pre) by (destruct PreH6 as (Hlen1' & _); assumption).
      assert (Hi_lt : (Z.to_nat i < Datatypes.length rows1)%nat).
      { rewrite Hlen_eq in PreH4. rewrite Zlength_correct in PreH4.
        apply Nat2Z.inj_lt. rewrite Nat2Z.id. rewrite Z2Nat.id; lia. }
      remember (Z.to_nat i) as n.
      clear Heqn.
      revert rows1 Hi_lt.
      induction n as [|n' IH]; intros rows1 Hi_lt.
      - simpl. destruct rows1 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl. reflexivity.
      - destruct rows1 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (Hn'_lt : n' < Datatypes.length rest) by (simpl in Hi_lt; lia).
        rewrite (IH rest Hn'_lt).
        reflexivity.
  - split; [| split; [| split; [| split]]].
    + destruct PreH7 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH7 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH6 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH6 as (Hlen1 & Hbound1 & _). lia.
    + sep cancel.
Qed.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof.
  unfold total_match_entail_wit_5.
  right.
  intros.
  unfold total_prefix_state_74.
  split.
  - split.
    + destruct PreH12 as (Hirange & Hnum1).
      destruct PreH9 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      rewrite Hlen1.
      assert (i = lst1_size_pre) by lia.
      subst i.
      split; [lia|].
      rewrite Hlen1.
      split; [lia| reflexivity].
    + destruct PreH12 as (Hirange & Hnum1).
      rewrite Hnum1.
      assert (i = lst1_size_pre) by lia.
      subst i.
      unfold total_prefix_len_z_74.
      reflexivity.
  - split.
    + destruct PreH9 as (Hlen1 & Hbound1 & _). lia.
    + split.
      * destruct PreH10 as (Hlen2 & Hbound2 & _). lia.
      * split.
        { destruct PreH10 as (Hlen2 & Hbound2 & _). lia. }
        split.
        { destruct PreH9 as (Hlen1 & Hbound1 & _). lia. }
        split.
        { destruct PreH9 as (Hlen1 & Hbound1 & _). lia. }
        split.
        { destruct PreH10 as (Hlen2 & Hbound2 & _). lia. }
        split.
        { destruct PreH10 as (Hlen2 & Hbound2 & _). lia. }
        split.
        { assumption. }
        split.
        { assumption. }
        assumption.
    + sep cancel.
Qed.

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof.
  unfold total_match_entail_wit_6.
  left.
  intros.
  exists row_ptr_2.
  sep cancel.
  - sep pure.
    split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
    + lia.
    + lia.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + assumption.
    + destruct PreH11 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      edestruct Hforall1 as (Hrow & Hvalid & Hlen).
      { split; [lia| lia]. }
      assumption.
    + destruct PreH11 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      edestruct Hforall1 as (Hrow & Hvalid & Hlen).
      { split; [lia| lia]. }
      rewrite Hlen.
      lia.
  - sep cancel.
    + sep cancel.
    + sep cancel.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof.
  unfold total_match_entail_wit_8.
  right.
  intros.
  unfold total_prefix_state_74.
  split.
  - split.
    + destruct PreH9 as (Hirange & Hnum2).
      split; [lia|].
      destruct PreH6 as (Hlen1 & Hbound1 & Htotal1 & Hforall1).
      rewrite Hlen1.
      destruct Hirange as [Hlo Hhi].
      split; [lia| assumption].
    + rewrite PreH1.
      unfold total_prefix_len_z_74.
      destruct PreH9 as (Hirange & Hnum2).
      rewrite Hnum2.
      unfold row_len_z_74.
      assert (Hlen_eq : Zlength rows2 = lst2_size_pre) by (destruct PreH6 as (Hlen1' & _); assumption).
      assert (Hi_lt : Z.to_nat i < Datatypes.length rows2).
      { rewrite Hlen_eq in PreH4. rewrite Zlength_correct in PreH4.
        apply Nat2Z.inj_lt. rewrite Nat2Z.id. rewrite Z2Nat.id; lia. }
      remember (Z.to_nat i) as n.
      clear Heqn.
      revert rows2 Hi_lt.
      induction n as [|n' IH]; intros rows2 Hi_lt.
      - simpl. destruct rows2 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl. reflexivity.
      - destruct rows2 as [|row rest]; [simpl in Hi_lt; lia|].
        simpl.
        assert (Hn'_lt : n' < Datatypes.length rest) by (simpl in Hi_lt; lia).
        rewrite (IH rest Hn'_lt).
        reflexivity.
  - split; [| split; [| split; [| split]]].
    + destruct PreH7 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH7 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH5 as (Hlen1 & Hbound1 & _). lia.
    + destruct PreH5 as (Hlen1 & Hbound1 & _). lia.
    + sep cancel.
Qed.

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof.
  unfold total_match_return_wit_1.
  left.
  exists lst1_pre, rows1, lst1_size_pre.
  sep cancel.
  sep pure.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - assumption.
  - destruct PreH10 as (Hlen1 & Hbound1 & Htotal1 & Hforall1). lia.
  - destruct PreH10 as (Hlen1 & Hbound1 & Htotal1 & Hforall1). lia.
  - unfold problem_74_spec_z.
    unfold problem_74_spec.
    left.
    split; [| reflexivity].
    destruct PreH13 as (Hirange1 & Hnum1_eq).
    destruct PreH14 as (Hirange2 & Hnum2_eq).
    rewrite Hnum1_eq, Hnum2_eq.
    assert (Hsum1 : rows_total_len_z_74 rows1 = fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows1) 0).
    { clear. revert rows1. induction rows1 as [|row rest IH]; [reflexivity|].
      simpl. unfold rows_to_strings_z_74. simpl. rewrite IH. reflexivity. }
    assert (Hsum2 : rows_total_len_z_74 rows2 = fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows2) 0).
    { clear. revert rows2. induction rows2 as [|row rest IH]; [reflexivity|].
      simpl. unfold rows_to_strings_z_74. simpl. rewrite IH. reflexivity. }
    rewrite Hsum1, Hsum2.
    assumption.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof.
  unfold total_match_return_wit_2.
  right.
  exists lst2_pre, rows2, lst2_size_pre.
  sep cancel.
  sep pure.
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - assumption.
  - destruct PreH11 as (Hlen1 & Hbound1 & Htotal1 & Hforall1). lia.
  - destruct PreH11 as (Hlen1 & Hbound1 & Htotal1 & Hforall1). lia.
  - unfold problem_74_spec_z.
    unfold problem_74_spec.
    right.
    split; [| reflexivity].
    destruct PreH13 as (Hirange1 & Hnum1_eq).
    destruct PreH14 as (Hirange2 & Hnum2_eq).
    rewrite Hnum1_eq, Hnum2_eq.
    assert (Hsum1 : rows_total_len_z_74 rows1 = fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows1) 0).
    { clear. revert rows1. induction rows1 as [|row rest IH]; [reflexivity|].
      simpl. unfold rows_to_strings_z_74. simpl. rewrite IH. reflexivity. }
    assert (Hsum2 : rows_total_len_z_74 rows2 = fold_left (fun acc s => acc + String.length s) (rows_to_strings_z_74 rows2) 0).
    { clear. revert rows2. induction rows2 as [|row rest IH]; [reflexivity|].
      simpl. unfold rows_to_strings_z_74. simpl. rewrite IH. reflexivity. }
    rewrite Hsum1, Hsum2.
    assumption.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.