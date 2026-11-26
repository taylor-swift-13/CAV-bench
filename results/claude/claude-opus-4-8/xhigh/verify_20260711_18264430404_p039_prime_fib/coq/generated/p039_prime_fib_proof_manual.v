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
From SimpleC.EE.CAV.verify_20260711_18264430404_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260711_18264430404_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p039_prime_fib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_1 : prime_fib_safety_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_2 : prime_fib_safety_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  pre_process.
  pose proof (pf_state_bounds count f2 (f1 + f2) PreH4) as Hb.
  entailer!; lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_1 : prime_fib_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_2 : prime_fib_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1_split_goal_1 : prime_fib_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  aggressive_pre_process.
  entailer!.
  unfold pf_state. left. repeat split; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_1 : prime_fib_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_2 : prime_fib_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_3 : prime_fib_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_4 : prime_fib_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  aggressive_pre_process.
  pose proof (pf_state_bounds count f2 (f1 + f2) PreH4) as Hb.
  entailer!; try lia; intros _ k Hk; lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3_split_goal_1 : prime_fib_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  aggressive_pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1_split_goal_1 : prime_fib_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  entailer!.
  exact (pf_state_prime_step count f1 f2 n_pre w PreH8 PreH5 PreH2 (PreH11 PreH19) PreH4 PreH18 PreH1).
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2_split_goal_1 : prime_fib_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  entailer!.
  destruct (PreH10 PreH19) as [[[[H2 H3] H5] H13] H89].
  exact (pf_state_nonprime_step count f1 f2 PreH8 H2 H3 H5 H13 H89).
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3_split_goal_1 : prime_fib_entail_wit_4_3_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  entailer!.
  assert (Hnp : ~ (f1 = 2 \/ f1 = 3 \/ f1 = 5 \/ f1 = 13 \/ f1 = 89)).
  { intro Hor.
    apply (prime_candidate_mod_nonzero f1 w PreH6 PreH3 Hor).
    exact PreH2. }
  apply (pf_state_nonprime_step count f1 f2 PreH9);
    intro Heq; apply Hnp; tauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1_split_goal_1 : prime_fib_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  pre_process.
  entailer!.
  exact (pf_state_prime_return count_2 f1 f2_2 n_pre w PreH8 PreH5 PreH2 (PreH11 PreH19) PreH4 PreH18 PreH1).
Qed.
