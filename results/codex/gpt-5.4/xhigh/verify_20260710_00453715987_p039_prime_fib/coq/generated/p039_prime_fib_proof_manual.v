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
From SimpleC.EE.CAV.verify_20260710_00453715987_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260710_00453715987_p039_prime_fib Require Import p039_prime_fib_proof_auto.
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
  left; intros; pre_process; split_pures.
  - dump_pre_spatial.
    pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
    lia.
  - dump_pre_spatial.
    pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
    lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  left; intros; pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    apply pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      intros _ k Hk.
      exfalso; lia.
    + dump_pre_spatial.
      pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
      lia.
    + dump_pre_spatial.
      pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
      lia.
    + dump_pre_spatial.
      pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
      lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  right; intros; pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  right; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    pose proof (PreH11 PreH19) as Hnodiv.
    eapply (pf_state_prime_step count f1 f2 n_pre w); eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  right; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    pose proof (PreH10 PreH19) as Hnp.
    destruct Hnp as [[[[Hneq2 Hneq3] Hneq5] Hneq13] Hneq89].
    eapply pf_state_nonprime_step; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  right; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (~ (f1 = 2 \/ f1 = 3 \/ f1 = 5 \/ f1 = 13 \/ f1 = 89)) as Hnot_prime_candidate.
    {
      intro Hcand.
      pose proof (prime_candidate_mod_nonzero f1 w PreH6 PreH3 Hcand) as Hnz.
      contradiction.
    }
    assert (f1 <> 2) by (intro Heq; apply Hnot_prime_candidate; left; exact Heq).
    assert (f1 <> 3) by (intro Heq; apply Hnot_prime_candidate; right; left; exact Heq).
    assert (f1 <> 5) by (intro Heq; apply Hnot_prime_candidate; right; right; left; exact Heq).
    assert (f1 <> 13) by (intro Heq; apply Hnot_prime_candidate; right; right; right; left; exact Heq).
    assert (f1 <> 89) by (intro Heq; apply Hnot_prime_candidate; right; right; right; right; exact Heq).
    eapply pf_state_nonprime_step; eauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  left; intros; pre_process; split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    pose proof (PreH11 PreH19) as Hnodiv.
    eapply (pf_state_prime_return count_2 f1 f2_2 n_pre w); eauto.
Qed.
