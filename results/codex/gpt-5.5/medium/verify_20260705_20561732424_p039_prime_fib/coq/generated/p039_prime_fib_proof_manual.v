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
From SimpleC.EE.CAV.verify_20260705_20561732424_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260705_20561732424_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_20561732424_p039_prime_fib.p039_prime_fib_lib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_1 : prime_fib_safety_wit_5_split_goal_1.
Proof.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_2 : prime_fib_safety_wit_5_split_goal_2.
Proof.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_1 : prime_fib_safety_wit_8_split_goal_1.
Proof.
  pre_process; entailer!.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_2 : prime_fib_safety_wit_8_split_goal_2.
Proof.
  pre_process; entailer!.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  right; intros.
  pre_process; entailer!.
Qed.

Lemma proof_of_prime_fib_entail_wit_1_split_goal_1 : prime_fib_entail_wit_1_split_goal_1.
Proof.
  pre_process; unfold pf_state; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right; intros.
  pre_process; unfold pf_state; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_1 : prime_fib_entail_wit_2_split_goal_1.
Proof.
  pre_process; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_2 : prime_fib_entail_wit_2_split_goal_2.
Proof.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_3 : prime_fib_entail_wit_2_split_goal_3.
Proof.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_4 : prime_fib_entail_wit_2_split_goal_4.
Proof.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH4; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3_split_goal_1 : prime_fib_entail_wit_3_split_goal_1.
Proof.
  pre_process; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  right; intros.
  pre_process; entailer!; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1_split_goal_1 : prime_fib_entail_wit_4_1_split_goal_1.
Proof.
  pre_process; unfold pf_state in PreH8.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia.
  exfalso.
  assert (2 <= 2 /\ 2 < w) by nia.
  specialize (PreH11 PreH19 2 H).
  vm_compute in PreH11; congruence.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH8.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia.
  exfalso.
  assert (2 <= 2 /\ 2 < w) by nia.
  specialize (PreH11 PreH19 2 H).
  vm_compute in PreH11; congruence.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2_split_goal_1 : prime_fib_entail_wit_4_2_split_goal_1.
Proof.
  pre_process; unfold pf_state in PreH8.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH8.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3_split_goal_1 : prime_fib_entail_wit_4_3_split_goal_1.
Proof.
  pre_process; unfold pf_state in PreH9.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia;
    try (vm_compute in PreH2; congruence);
    try (vm_compute in PreH3; lia).
  - assert (w = 2) by nia.
    subst; vm_compute in PreH2; congruence.
  - assert (w = 2 \/ w = 3) by nia.
    destruct H as [H | H]; subst; vm_compute in PreH2; congruence.
  - assert (w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/
            w = 6 \/ w = 7 \/ w = 8 \/ w = 9) by nia.
    repeat match goal with
    | H: _ \/ _ |- _ => destruct H as [H | H]
    end; subst; vm_compute in PreH2; congruence.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH9.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; unfold pf_state; entailer!; try lia;
    try (vm_compute in PreH2; congruence);
    try (vm_compute in PreH3; lia).
  - assert (w = 2) by nia.
    subst; vm_compute in PreH2; congruence.
  - assert (w = 2 \/ w = 3) by nia.
    destruct H as [H | H]; subst; vm_compute in PreH2; congruence.
  - assert (w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/
            w = 6 \/ w = 7 \/ w = 8 \/ w = 9) by nia.
    repeat match goal with
    | H: _ \/ _ |- _ => destruct H as [H | H]
    end; subst; vm_compute in PreH2; congruence.
Qed.

Lemma proof_of_prime_fib_return_wit_1_split_goal_1 : prime_fib_return_wit_1_split_goal_1.
Proof.
  pre_process; unfold pf_state in PreH8; unfold prime_fib_spec; entailer!.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; try lia.
  - exfalso.
    assert (2 <= 2 /\ 2 < w) by nia.
    specialize (PreH11 PreH19 2 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 3 /\ 3 < w) by nia.
    specialize (PreH11 PreH19 3 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 2 /\ 2 < w) by nia.
    specialize (PreH11 PreH19 2 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 5 /\ 5 < w) by nia.
    specialize (PreH11 PreH19 5 H).
    vm_compute in PreH11; congruence.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  right; intros.
  pre_process; unfold pf_state in PreH8; unfold prime_fib_spec; entailer!.
  repeat match goal with
  | H: _ \/ _ |- _ => destruct H as [H | H]
  | H: _ /\ _ |- _ => destruct H as [? H]
  end; subst; try lia.
  - exfalso.
    assert (2 <= 2 /\ 2 < w) by nia.
    specialize (PreH11 PreH19 2 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 3 /\ 3 < w) by nia.
    specialize (PreH11 PreH19 3 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 2 /\ 2 < w) by nia.
    specialize (PreH11 PreH19 2 H).
    vm_compute in PreH11; congruence.
  - exfalso.
    assert (2 <= 5 /\ 5 < w) by nia.
    specialize (PreH11 PreH19 5 H).
    vm_compute in PreH11; congruence.
Qed.
