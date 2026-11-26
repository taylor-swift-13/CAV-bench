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
From SimpleC.EE.CAV.verify_20260706_1232537327_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_1232537327_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_1232537327_p024_largest_divisor.deps.p024_largest_divisor.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  pre_process. dump_pre_spatial. split.
  - destruct (Z.eq_dec i 2) as [Hieq | Hineq].
    + rewrite Hieq in PreH1. exact PreH1.
    + apply (PreH5 2); lia.
  - assert (i + 1 - 1 = i) by lia. rewrite H. exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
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

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  aggressive_pre_process. split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. split.
      * destruct (Z.eq_dec i 2) as [Hieq | Hineq].
        -- rewrite Hieq in PreH1. exact PreH1.
        -- apply (PreH5 2); lia.
      * assert (i + 1 - 1 = i) by lia. rewrite H. exact PreH1.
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

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold problem_24_spec_z. repeat split.
  - replace n_pre with (n_pre * 1) by ring. apply Z.rem_mul. lia.
  - lia.
  - apply (no_small_divisor_implies_prime n_pre i).
    + lia. + lia. + exact PreH1. + exact PreH4.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_24_spec_z. repeat split.
    + replace n_pre with (n_pre * 1) by ring. apply Z.rem_mul. lia.
    + lia.
    + apply (no_small_divisor_implies_prime n_pre i).
      * lia. * lia. * exact PreH1. * exact PreH4.
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold problem_24_spec_z. repeat split.
  - assert (Hni : n_pre = i * (n_pre / i)) by (apply rem_zero_div_exact; [lia | assumption]).
    assert (Hneq : n_pre / i <> 0).
    { destruct (Z.le_gt_cases (n_pre / i) 0) as [Hle | Hgt].
      - exfalso. nia.
      - lia. }
    apply (proj2 (Zrem_divides n_pre (n_pre / i))).
    exists i. nia.
  - assert (Hni : n_pre = i * (n_pre / i)) by (apply rem_zero_div_exact; [lia | assumption]).
    nia.
  - assert (Hilt : i < n_pre) by nia.
    apply (smallest_divisor_gives_largest n_pre i).
    + lia. + lia. + exact Hilt. + exact PreH1. + exact PreH5.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_24_spec_z. repeat split.
    + assert (Hni : n_pre = i * (n_pre / i)) by (apply rem_zero_div_exact; [lia | assumption]).
      apply Z.rem_divide; [nia | exists i; ring].
    + assert (Hni : n_pre = i * (n_pre / i)) by (apply rem_zero_div_exact; [lia | assumption]).
      nia.
    + assert (Hilt : i < n_pre) by nia.
      apply (smallest_divisor_gives_largest n_pre i).
      * lia. * lia. * exact Hilt. * exact PreH1. * exact PreH5.
Qed.
