Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_19480413040_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  match goal with
  | Hcp : count_nums_prefix _ _ _ |- _ =>
      unfold count_nums_prefix, count_nums_impl in Hcp;
      destruct Hcp as [_ Hcp0];
      rewrite Hcp0
  end.
  assert (Hbound : Z.of_nat
      (length
         (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i).
  {
    assert (Hlen_le :
      (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))
      <= length (sublist 0 i input_l))%nat) by apply filter_length_le.
    assert (Hsublen : length (sublist 0 i input_l) = Z.to_nat (i - 0)).
    { apply sublist_length; lia. }
    replace (Z.to_nat (i - 0)) with (Z.to_nat i) in Hsublen by lia.
    apply Nat2Z.inj_le in Hlen_le.
    rewrite Hsublen in Hlen_le.
    rewrite Z2Nat.id in Hlen_le by lia.
    exact Hlen_le.
  }
  entailer!.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  unfold digit_scan_state in H12.
  destruct H12 as [_ [fuel [_ [_ [Hsum0 [Hsum_bound _]]]]]].
  assert (Hmod_range : 0 <= w % 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (Hmod_le : w % 10 <= w) by lia.
  assert (Hmod_nonneg : 0 <= w % 10) by lia.
  entailer!.
  - assert (Hz : -2147483648 <= sum + w % 10) by nia.
    exact Hz.
  - assert (Hz : sum + w % 10 <= 2147483647) by lia.
    exact Hz.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  unfold digit_scan_state in H13.
  destruct H13 as [_ [fuel [Hw_range [_ [Hsum_nonneg [Hsum_bound _]]]]]].
  split_pures.
  all: lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hcp : count_nums_prefix _ _ _ |- _ =>
      unfold count_nums_prefix, count_nums_impl in Hcp;
      destruct Hcp as [_ Hcp0];
      rewrite Hcp0
  end.
  assert (Hbound : Z.of_nat
      (length
         (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))) <= i).
  {
    assert (Hlen_le :
      (length (filter (fun z : Z => Z.gtb (sum_digits z) 0) (sublist 0 i input_l))
      <= length (sublist 0 i input_l))%nat) by apply filter_length_le.
    assert (Hsublen : length (sublist 0 i input_l) = Z.to_nat (i - 0)).
    { apply sublist_length; lia. }
    replace (Z.to_nat (i - 0)) with (Z.to_nat i) in Hsublen by lia.
    apply Nat2Z.inj_le in Hlen_le.
    rewrite Hsublen in Hlen_le.
    rewrite Z2Nat.id in Hlen_le by lia.
    exact Hlen_le.
  }
  entailer!.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + exact H1.
    + exact H2.
    + exact H3.
    + unfold count_nums_prefix, count_nums_impl.
      split; [lia|].
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + rewrite H.
      apply Z.abs_nonneg.
    + destruct H9 as Hrange.
      specialize (Hrange i).
      lia.
    + destruct H9 as Hrange.
      specialize (Hrange i).
      lia.
    + unfold digit_scan_state.
      split.
      * rewrite H. apply Z.abs_nonneg.
      * exists 11%nat.
        rewrite H.
        split.
        { split; [apply Z.abs_nonneg|lia]. }
        split.
        { change (10 ^ Z.of_nat 11) with 100000000000.
          rewrite H.
          assert (Z.abs (Znth i input_l 0) <= INT_MAX) by (destruct H9 as Hrange; specialize (Hrange i); lia).
          lia. }
        split.
        { lia. }
        split.
        { rewrite H.
          assert (Z.abs (Znth i input_l 0) <= INT_MAX) by (destruct H9 as Hrange; specialize (Hrange i); lia).
          lia. }
        simpl.
        rewrite Z.ltb_ge by (rewrite H; apply Z.abs_nonneg).
        lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
    + assert (0 <= w / 10) by apply Z.div_pos; lia.
      lia.
    + exact H11.
    + exact H12.
    + unfold digit_scan_state in H13.
      destruct H13 as [Horig [fuel [Hrange [Hpow [Hsum0 [Hsumw Heq]]]]]].
      destruct fuel as [|fuel'].
      { simpl in Hpow. lia. }
      unfold digit_scan_state.
      split; [exact Horig|].
      exists fuel'.
      split.
      * split.
        { apply Z.div_pos; lia. }
        { apply Z.div_le_upper_bound; lia. }
      * split.
        { assert (10 ^ Z.of_nat fuel' > 0) by apply Z.pow_pos_nonneg; lia.
          assert (w < 10 * 10 ^ Z.of_nat fuel') by (simpl in Hpow; lia).
          apply Z.div_lt_upper_bound; lia. }
        split.
        { lia. }
        split.
        { assert (w mod 10 <= w) by (apply Z.mod_le; lia).
          lia. }
        simpl in Heq.
        rewrite Z.ltb_ge in Heq by lia.
        exact Heq.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + exact H4.
    + exact H5.
    + exact H6.
    + unfold count_nums_prefix in *.
      destruct H7 as [Hibound Hnum].
      split; [lia|].
      unfold count_nums_impl in *.
      rewrite Hnum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite filter_app.
      simpl.
      rewrite Z.gtb_lt by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  unfold digit_scan_state in H13.
  destruct H13 as [_ [fuel [Hrange [_ [_ [_ Heq]]]]]].
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + exact H4.
    + exact H5.
    + exact H6.
    + unfold count_nums_prefix in *.
      destruct H7 as [Hibound Hnum].
      split; [lia|].
      unfold count_nums_impl in *.
      rewrite Hnum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite filter_app.
      simpl.
      assert (Hsdl : signed_digit_loop fuel w sum = sum - w).
      { destruct (w <? 10) eqn:Hw10; [reflexivity|apply Z.ltb_ge in Hw10; lia]. }
      rewrite <- Heq in Hsdl.
      rewrite Hsdl.
      rewrite H9.
      rewrite Z.gtb_lt by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  unfold digit_scan_state in H13.
  destruct H13 as [_ [fuel [Hrange [_ [_ [_ Heq]]]]]].
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + lia.
    + lia.
    + lia.
    + lia.
    + exact H4.
    + exact H5.
    + exact H6.
    + unfold count_nums_prefix in *.
      destruct H7 as [Hibound Hnum].
      split; [lia|].
      unfold count_nums_impl in *.
      rewrite Hnum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i i input_l) by lia.
      rewrite filter_app.
      simpl.
      assert (Hsdl : signed_digit_loop fuel w sum = sum - w).
      { destruct (w <? 10) eqn:Hw10; [reflexivity|apply Z.ltb_ge in Hw10; lia]. }
      rewrite <- Heq in Hsdl.
      rewrite Hsdl.
      rewrite H9.
      rewrite Z.gtb_ge by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - unfold problem_108_spec.
    unfold count_nums_prefix in H7.
    destruct H7 as [_ Hnum].
    assert (i = n_size_pre) by lia.
    subst i.
    unfold count_nums_impl in Hnum |- *.
    rewrite Hnum.
    replace (sublist 0 n_size_pre input_l) with input_l.
    + reflexivity.
    + rewrite H5.
      apply sublist_same.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  destruct H9 as Hrange.
  specialize (Hrange i).
  split_pures.
  all: lia.
Qed.
