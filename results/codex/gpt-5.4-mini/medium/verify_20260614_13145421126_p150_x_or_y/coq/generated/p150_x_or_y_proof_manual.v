Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260614_13145421126_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Ltac prove_loop_bound :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  first [
    match goal with
    | Hnle : ?n <= Int.max_signed, H0 : ?i <= ?n ÷ ?i |- _ =>
        assert (Hnmax : n <= 2147483647) by (cbv [Int.max_signed] in Hnle; exact Hnle);
        assert (Hmul2 : i * i <= i * (n ÷ i)) by (apply Z.mul_le_mono_nonneg_l; [lia | exact H0]);
        assert (Hmul1 : i * (n ÷ i) <= n) by (apply Z.mul_quot_le; lia);
        assert (Hsq : i * i <= n) by nia;
        assert (Hle : i + 1 <= i * i) by nia;
        nia
    end
  | match goal with
    | Hi_ge : ?i >= Int.min_signed |- _ => nia
    end
  ].

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_11 : p150_x_or_y_safety_wit_11.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_12 : p150_x_or_y_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Proof.
  pre_process.
  unfold store_int.
  entailer!.
  destruct H7 as [_ [Hnle Hnmin]].
  assert (Hnmax : n_pre <= 2147483647) by (cbv [Int.max_signed] in Hnle; exact Hnle).
  assert (Hmul2 : i * i <= i * (n_pre ÷ i)) by (apply Z.mul_le_mono_nonneg_l; [lia | exact H0]).
  assert (Hmul1 : i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
  assert (Hsq : i * i <= n_pre) by nia.
  assert (Hle : i + 1 <= i * i) by nia.
  nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Proof.
  pre_process.
  unfold store_int.
  entailer!.
  destruct H9 as [_ [Hnle Hnmin]].
  assert (Hnmax : n_pre <= 2147483647) by (cbv [Int.max_signed] in Hnle; exact Hnle).
  assert (Hmul2 : i * i <= i * (n_pre ÷ i)) by (apply Z.mul_le_mono_nonneg_l; [lia | exact H0]).
  assert (Hmul1 : i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
  assert (Hsq : i * i <= n_pre) by nia.
  assert (Hle : i + 1 <= i * i) by nia.
  nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Proof.
  pre_process.
  unfold store_int.
  entailer!.
  destruct H9 as [_ [Hnle Hnmin]].
  assert (Hnmax : n_pre <= 2147483647) by (cbv [Int.max_signed] in Hnle; exact Hnle).
  assert (Hmul2 : i * i <= i * (n_pre ÷ i)) by (apply Z.mul_le_mono_nonneg_l; [lia | exact H0]).
  assert (Hmul1 : i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
  assert (Hsq : i * i <= n_pre) by nia.
  assert (Hle : i + 1 <= i * i) by nia.
  nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Proof.
  pre_process.
  unfold store_int.
  entailer!.
  destruct H7 as [_ [Hnle Hnmin]].
  assert (Hnmax : n_pre <= 2147483647) by (cbv [Int.max_signed] in Hnle; exact Hnle).
  assert (Hmul2 : i * i <= i * (n_pre ÷ i)) by (apply Z.mul_le_mono_nonneg_l; [lia | exact H0]).
  assert (Hmul1 : i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
  assert (Hsq : i * i <= n_pre) by nia.
  assert (Hle : i + 1 <= i * i) by nia.
  nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_17 : p150_x_or_y_safety_wit_17.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_18 : p150_x_or_y_safety_wit_18.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    left.
    repeat split; try lia.
    intros j Hj.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    right.
    exists i.
    repeat split; try lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    left.
    repeat split; try lia.
    intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hlt | Heq].
    + apply H4. lia.
    + subst j. exact H1.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    right.
    exists j_3.
    repeat split; try lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    left.
    repeat split; try lia.
    intros j Hj.
    destruct (Z_lt_ge_dec j i) as [Hlt | Heq].
    + apply H4. lia.
    + subst j. exact H1.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_1 : p150_x_or_y_entail_wit_3_1.
Proof.
  pre_process.
  exfalso.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_2 : p150_x_or_y_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_4_1 : p150_x_or_y_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_4_2 : p150_x_or_y_entail_wit_4_2.
Proof.
  pre_process.
  exfalso.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intros Hprime.
      apply prime_alt in Hprime.
      destruct Hprime as [Hpos Hnodiv].
      exfalso.
      pose proof (Zmod_divide n_pre j ltac:(lia)) as Hdiv.
      specialize (Hnodiv j).
      assert (Hjrng : 1 < j < n_pre) by lia.
      specialize (Hnodiv Hjrng).
      apply Hnodiv.
      exact Hdiv.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_150_spec.
    assert (Hprime : prime n_pre).
    {
      apply prime_alt.
      split.
      - lia.
      - intros m Hm.
        destruct Hm as [Hm1 Hm2].
        intro Hdiv.
        destruct (Z_le_gt_dec i m) as [Him | Hmi].
        + assert (Hqeq : n_pre = m * (n_pre ÷ m)).
          {
            apply Zdivide_Zdiv_eq; try lia.
            exact Hdiv.
          }
          assert (Hqdiv : (n_pre ÷ m) | n_pre).
          {
            apply Zdivide_intro with (q := m).
            exact Hqeq.
          }
          assert (Hqpos : 0 < n_pre ÷ m) by (apply Zdivide_Zdiv_lt_pos; lia).
          assert (Hqneq1 : n_pre ÷ m <> 1).
          {
            intro Hq1.
            rewrite Hq1 in Hqeq.
            lia.
          }
          assert (Hqge2 : 2 <= n_pre ÷ m) by lia.
          assert (Hq_lt_i : n_pre ÷ m < i).
          {
            eapply Z.lt_le_trans.
            - apply Z.quot_le_compat_l; try lia.
            - lia.
          }
          specialize (H4 (n_pre ÷ m)).
          assert (Hrange : 2 <= n_pre ÷ m /\ n_pre ÷ m < i) by lia.
          specialize (H4 Hrange).
          assert (Hmod : n_pre % (n_pre ÷ m) = 0).
          {
            apply Zdivide_mod.
            exact Hqdiv.
          }
          lia.
        + assert (Hmod : n_pre % m = 0).
          {
            apply Zdivide_mod.
            exact Hdiv.
          }
          specialize (H4 m).
          assert (Hrange : 2 <= m /\ m < i) by lia.
          specialize (H4 Hrange).
          lia.
    }
    split.
    + intros _. reflexivity.
    + intros Hnotprime. exfalso. exact (Hnotprime Hprime).
Qed.
