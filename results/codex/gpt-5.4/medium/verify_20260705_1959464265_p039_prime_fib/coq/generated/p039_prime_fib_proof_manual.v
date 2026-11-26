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
From SimpleC.EE.CAV.verify_20260705_1959464265_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260705_1959464265_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260705_1959464265_p039_prime_fib Require Import coins_39.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  right; intros.
  pre_process.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  right; intros.
  pre_process.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right; intros.
  pre_process.
  apply pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right; intros.
  pre_process.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  right; intros.
  pre_process.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  right; intros.
  pre_process.
  apply pf_state_prime_continue with (n := n_pre) (w := w); auto.
  - intro Hc. apply (PreH10 (2)); nia.
  - intro Hc. apply (PreH10 (3)); nia.
  - intro Hc. apply (PreH10 (2)); nia.
  - intro Hc. apply (PreH10 (5)); nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  right; intros.
  pre_process.
  apply pf_state_composite_continue; auto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  right; intros.
  pre_process.
  apply pf_state_composite_continue; auto.
  - intro Hc. subst. nia.
  - intro Hc. subst. nia.
  - intro Hc. subst. nia.
  - intro Hc. subst. nia.
  - intro Hc. subst. nia.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  right; intros.
  pre_process.
  apply pf_state_prime_result with (count := count_2) (n := n_pre) (nxt := f2_2); auto.
  - intro Hc. apply (PreH10 2); nia.
  - intro Hc. apply (PreH10 3); nia.
  - intro Hc. apply (PreH10 2); nia.
  - intro Hc. apply (PreH10 5); nia.
Qed.
