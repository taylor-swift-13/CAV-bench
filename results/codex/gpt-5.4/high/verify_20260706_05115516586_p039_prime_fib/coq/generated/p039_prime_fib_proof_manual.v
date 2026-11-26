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
From SimpleC.EE.CAV.verify_20260706_05115516586_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260706_05115516586_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_05115516586_p039_prime_fib.p039_prime_fib_lib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_1 : prime_fib_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [_ [Hnxtlo Hnext]]].
  lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_2 : prime_fib_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [_ [Hnxtlo Hnext]]].
  lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  - destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [_ [Hnxtlo Hnext]]].
    lia.
  - destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [_ [_ Hnext]]].
    nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_1 : prime_fib_safety_wit_8_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_2 : prime_fib_safety_wit_8_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1_split_goal_1 : prime_fib_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  apply pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_1 : prime_fib_entail_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_2 : prime_fib_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [Hcur _].
  lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_3 : prime_fib_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [Hcur_hi _]].
  lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_4 : prime_fib_entail_wit_2_split_goal_4.
Proof.
  pre_process.
  entailer!.
  destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [Hcur _].
  lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  - destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [Hcur _].
    lia.
  - destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [_ [Hcur_hi _]].
    lia.
  - destruct (pf_state_bounds count f2 (f1 + f2) PreH4) as [Hcur _].
    lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3_split_goal_1 : prime_fib_entail_wit_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1_split_goal_1 : prime_fib_entail_wit_4_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  pose proof (pf_state_prime_cases _ _ _ _ PreH8 (PreH11 PreH19) PreH5 PreH2) as Hcases.
  destruct Hcases as
      [[-> [-> ->]] | [[-> [-> ->]] | [[-> [-> ->]] | [[-> [-> ->]] |
      [-> [-> ->]]]]]].
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - assert (n_pre = 5) by nia.
    nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  right.
  pre_process.
  entailer!.
  pose proof (pf_state_prime_cases _ _ _ _ PreH8 (PreH11 PreH19) PreH5 PreH2) as Hcases.
  destruct Hcases as
      [[-> [-> ->]] | [[-> [-> ->]] | [[-> [-> ->]] | [[-> [-> ->]] |
      [-> [-> ->]]]]]].
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - unfold pf_state.
    firstorder nia.
  - assert (n_pre = 5) by nia.
    nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2_split_goal_1 : prime_fib_entail_wit_4_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply pf_state_nonprime_step.
  - exact PreH8.
  - apply PreH10.
    exact PreH19.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  right.
  pre_process.
  entailer!.
  eapply pf_state_nonprime_step.
  - exact PreH8.
  - apply PreH10.
    exact PreH19.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3_split_goal_1 : prime_fib_entail_wit_4_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply pf_state_nonprime_step.
  - exact PreH9.
  - eapply (pf_state_divisor_excludes_prime_fib count f1 f2 w); eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  right.
  pre_process.
  entailer!.
  eapply pf_state_nonprime_step.
  - exact PreH9.
  - eapply (pf_state_divisor_excludes_prime_fib count f1 f2 w); eauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1_split_goal_1 : prime_fib_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply prime_fib_spec_from_state; eauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  eapply prime_fib_spec_from_state; eauto.
Qed.
