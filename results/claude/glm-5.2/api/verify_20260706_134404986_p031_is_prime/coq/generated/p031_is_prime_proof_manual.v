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
From SimpleC.EE.CAV.verify_20260706_134404986_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260706_134404986_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_134404986_p031_is_prime.coins_31.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process. dump_pre_spatial. split.
  - destruct (Z.eq_dec i 2) as [Hieq | Hineq].
    + rewrite Hieq in PreH1. exact PreH1.
    + apply (PreH6 2); lia.
  - assert (i + 1 - 1 = i) by lia. rewrite H. exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process. dump_pre_spatial.
  assert (Hsq : 46340 * 46340 = 2147395600) by reflexivity.
  assert (Hneq : i <> 46340).
  { intro Hi. subst i.
    rewrite Hsq in PreH2.
    assert (Hn : n_pre = 2147395600) by lia. subst n_pre.
    rewrite <- Hsq in PreH1.
    assert (Hzero : (46340 * 46340) % 46340 = 0) by (vm_compute; reflexivity).
    rewrite Hzero in PreH1. lia. }
  lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  aggressive_pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. split.
      * destruct (Z.eq_dec i 2) as [Hieq | Hineq].
        -- rewrite Hieq in PreH1. exact PreH1.
        -- apply (PreH6 2); lia.
      * assert (i + 1 - 1 = i) by lia. rewrite H. exact PreH1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hsq : 46340 * 46340 = 2147395600) by reflexivity.
      assert (Hneq : i <> 46340).
      { intro Hi. subst i.
        rewrite Hsq in PreH2.
        assert (Hn : n_pre = 2147395600) by lia. subst n_pre.
        rewrite <- Hsq in PreH1.
        assert (Hzero : (46340 * 46340) % 46340 = 0) by (vm_compute; reflexivity).
        rewrite Hzero in PreH1. lia. }
      lia.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold problem_31_spec_z, IsPrime_z.
  split.
  - intros. reflexivity.
  - intros. split.
    + lia.
    + intros d Hd1 Hd2.
      assert (Hn_le : 2 <= n_pre) by lia.
      assert (Hno_small := no_small_divisor_implies_prime n_pre i Hn_le PreH2 PreH1 PreH5).
      assert (Hd3 : 0 < d /\ d < n_pre) by (split; [lia | assumption]).
      specialize (Hno_small d Hd3).
      intro Hrem. apply Hno_small in Hrem. lia.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime_z.
    split.
    + intros. reflexivity.
    + intros. split.
      * lia.
      * intros d Hd1 Hd2.
        assert (Hn_le : 2 <= n_pre) by lia.
        assert (Hno_small := no_small_divisor_implies_prime n_pre i Hn_le PreH2 PreH1 PreH5).
        assert (Hd3 : 0 < d /\ d < n_pre) by (split; [lia | assumption]).
        specialize (Hno_small d Hd3).
        intro Hrem. apply Hno_small in Hrem. lia.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold problem_31_spec_z, IsPrime_z.
  split.
  - intro H. destruct H as [_ Hforall].
    assert (Hi : 1 < i) by lia.
    assert (Hilt : i < n_pre) by nia.
    specialize (Hforall i Hi Hilt).
    exfalso. exact (Hforall PreH1).
  - intro H. discriminate H.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime_z.
    split.
    + intro H. destruct H as [_ Hforall].
      assert (Hi : 1 < i) by lia.
      assert (Hilt : i < n_pre) by nia.
      specialize (Hforall i Hi Hilt).
      exfalso. exact (Hforall PreH1).
    + intro H. discriminate H.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold problem_31_spec_z, IsPrime_z.
  split.
  - intro H. destruct H as [Hgt _]. lia.
  - intro H. discriminate H.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime_z.
    split.
    + intro H. destruct H as [Hgt _]. lia.
    + intro H. discriminate H.
Qed.
