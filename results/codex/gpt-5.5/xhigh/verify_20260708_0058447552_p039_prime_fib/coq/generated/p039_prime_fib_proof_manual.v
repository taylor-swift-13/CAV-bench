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
From SimpleC.EE.CAV.verify_20260708_0058447552_p039_prime_fib Require Import p039_prime_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p039_prime_fib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  unfold prime_fib_safety_wit_5.
  left.
  pre_process.
  split_pures; dump_pre_spatial;
    pose proof (pf_state_bounds count f2 (f1 + f2) PreH6);
    lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  unfold prime_fib_safety_wit_8.
  left.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  unfold prime_fib_entail_wit_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    replace (1 + 2) with 3 by lia.
    exact pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  unfold prime_fib_entail_wit_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + intros _ k Hk.
      destruct Hk as [Hklo Hkhi].
      lia.
    + pose proof (pf_state_bounds count f2 (f1 + f2) PreH6).
      lia.
    + pose proof (pf_state_bounds count f2 (f1 + f2) PreH6).
      lia.
    + pose proof (pf_state_bounds count f2 (f1 + f2) PreH6).
      lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  unfold prime_fib_entail_wit_3.
  right.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  unfold prime_fib_entail_wit_4_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    apply (pf_state_prime_step count f1 f2 n_pre w
             PreH10 PreH7 PreH2 (PreH13 PreH14) PreH6 PreH4 PreH1).
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  unfold prime_fib_entail_wit_4_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    destruct (PreH12 PreH14) as [[[[Hn2 Hn3] Hn5] Hn13] Hn89].
    eapply pf_state_nonprime_step; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  unfold prime_fib_entail_wit_4_3.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (Hn2 : f1 <> 2).
    { intro H; subst f1.
      assert (Hcand : 2 = 2 \/ 2 = 3 \/ 2 = 5 \/ 2 = 13 \/ 2 = 89)
        by (left; reflexivity).
      pose proof (prime_candidate_mod_nonzero 2 w PreH8 PreH3 Hcand) as Hnz.
      apply Hnz; exact PreH2. }
    assert (Hn3 : f1 <> 3).
    { intro H; subst f1.
      assert (Hcand : 3 = 2 \/ 3 = 3 \/ 3 = 5 \/ 3 = 13 \/ 3 = 89)
        by (right; left; reflexivity).
      pose proof (prime_candidate_mod_nonzero 3 w PreH8 PreH3 Hcand) as Hnz.
      apply Hnz; exact PreH2. }
    assert (Hn5 : f1 <> 5).
    { intro H; subst f1.
      assert (Hcand : 5 = 2 \/ 5 = 3 \/ 5 = 5 \/ 5 = 13 \/ 5 = 89)
        by (right; right; left; reflexivity).
      pose proof (prime_candidate_mod_nonzero 5 w PreH8 PreH3 Hcand) as Hnz.
      apply Hnz; exact PreH2. }
    assert (Hn13 : f1 <> 13).
    { intro H; subst f1.
      assert (Hcand : 13 = 2 \/ 13 = 3 \/ 13 = 5 \/ 13 = 13 \/ 13 = 89)
        by (right; right; right; left; reflexivity).
      pose proof (prime_candidate_mod_nonzero 13 w PreH8 PreH3 Hcand) as Hnz.
      apply Hnz; exact PreH2. }
    assert (Hn89 : f1 <> 89).
    { intro H; subst f1.
      assert (Hcand : 89 = 2 \/ 89 = 3 \/ 89 = 5 \/ 89 = 13 \/ 89 = 89)
        by (right; right; right; right; reflexivity).
      pose proof (prime_candidate_mod_nonzero 89 w PreH8 PreH3 Hcand) as Hnz.
      apply Hnz; exact PreH2. }
    eapply pf_state_nonprime_step; eauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  unfold prime_fib_return_wit_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    apply (pf_state_prime_return count f1 f2 n_pre w
             PreH10 PreH7 PreH2 (PreH13 PreH14) PreH6 PreH4 PreH1).
Qed.
