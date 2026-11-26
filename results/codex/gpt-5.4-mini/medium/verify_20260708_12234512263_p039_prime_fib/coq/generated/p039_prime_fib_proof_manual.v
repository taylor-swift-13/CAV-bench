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
From SimpleC.EE.CAV.verify_20260708_12234512263_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260708_12234512263_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p039_prime_fib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_1 : prime_fib_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  pose proof (pf_state_bounds _ _ _ PreH4) as H.
  destruct H as [_ [_ [_ [Hnext Hnextub]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_2 : prime_fib_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  pose proof (pf_state_bounds _ _ _ PreH4) as H.
  destruct H as [_ [_ [_ [Hnext Hnextub]]]].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  left.
  intros n_pre PreH1 PreH2 PreH3.
  pre_process.
  split_pures.
  - pose proof (pf_state_bounds _ _ _ PreH6) as Hbound.
    destruct Hbound as [_ [_ [_ [Hnext Hnextub]]]].
    dump_pre_spatial.
    lia.
  - pose proof (pf_state_bounds _ _ _ PreH6) as Hbound.
    destruct Hbound as [_ [_ [_ [Hnext Hnextub]]]].
    dump_pre_spatial.
    lia.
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
  intros n_pre PreH1 PreH2 PreH3.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1_split_goal_1 : prime_fib_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  replace (1 + 2) with 3 by lia.
  exact pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right.
  intros n_pre PreH1 PreH2 PreH3.
  apply derivable1s_coq_prop_andp_r.
  - apply derivable1_andp_elim2.
  - replace (1 + 2) with 3 by lia.
    exact pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_1 : prime_fib_entail_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_2 : prime_fib_entail_wit_2_split_goal_2.
Proof.
  intros n_pre f2 f1 count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  pose proof (pf_state_bounds _ _ _ PreH4) as H.
  destruct H as [Hcount [Hf2 [Hf2ub [Hsum Hsumub]]]].
  assert (Hbound : 2 <= f2 + 1) by (eapply Z.le_trans; [exact Hf2 | lia]).
  eapply (derivable1s_coq_prop_r (2 <= f2 + 1) (TT && emp)).
  exact Hbound.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_3 : prime_fib_entail_wit_2_split_goal_3.
Proof.
  intros n_pre f2 f1 count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  pose proof (pf_state_bounds _ _ _ PreH4) as H.
  destruct H as [Hcount [Hf2 [Hf2ub [Hsum Hsumub]]]].
  assert (Hbound : f2 <= 144) by (eapply Z.le_trans; [exact Hf2ub | lia]).
  apply derivable1s_coq_prop_r.
  exact Hbound.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_4 : prime_fib_entail_wit_2_split_goal_4.
Proof.
  intros n_pre f2 f1 count PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  pose proof (pf_state_bounds _ _ _ PreH4) as H.
  destruct H as [Hcount [Hf2 [Hf2ub [Hsum Hsumub]]]].
  apply derivable1s_coq_prop_r.
  exact Hf2.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right.
  intros.
  pre_process.
  pose proof (pf_state_bounds _ _ _ PreH4) as Hbounds.
  destruct Hbounds as [Hcount [Hf2 [Hf2ub [Hsum Hsumub]]]].
  entailer!.
Qed.

Lemma proof_of_prime_fib_entail_wit_3_split_goal_1 : prime_fib_entail_wit_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  left.
  intros.
  pre_process.
  assert (Hwle : w <= f1_2) by nia.
  dump_pre_spatial.
  entailer!.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1_split_goal_1 : prime_fib_entail_wit_4_1_split_goal_1.
Proof.
  pre_process.
  eapply pf_state_prime_step; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  left.
  intros.
  pre_process.
  repeat split; try assumption; try lia.
  - apply proof_of_prime_fib_entail_wit_4_1_split_goal_1.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2_split_goal_1 : prime_fib_entail_wit_4_2_split_goal_1.
Proof.
  pre_process.
  eapply pf_state_nonprime_step; eauto.
  specialize (PreH11 PreH19).
  tauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  left.
  intros.
  pre_process.
  repeat split; try assumption; try lia.
  - apply proof_of_prime_fib_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3_split_goal_1 : prime_fib_entail_wit_4_3_split_goal_1.
Proof.
  pre_process.
  assert (Hnp : f1 <> 2 /\ f1 <> 3 /\ f1 <> 5 /\ f1 <> 13 /\ f1 <> 89).
  {
    unfold pf_state in PreH9.
    repeat (destruct PreH9 as [PreH9 | PreH9]).
    all: destruct PreH9 as [Hc [Hf1 Hf2]]; subst.
    - lia.
    - assert (f1 % w <> 0) by (eapply prime_candidate_mod_nonzero; eauto; left; reflexivity).
      lia.
    - assert (f1 % w <> 0) by (eapply prime_candidate_mod_nonzero; eauto; right; left; reflexivity).
      lia.
    - right. right. right. right. left. repeat split; lia.
    - assert (f1 % w <> 0) by (eapply prime_candidate_mod_nonzero; eauto; right; right; right; left; reflexivity).
      lia.
    - right. right. right. right. right. right. left. repeat split; lia.
    - right. right. right. right. right. right. right. left. repeat split; lia.
    - right. right. right. right. right. right. right. right. repeat split; lia.
    - assert (f1 % w <> 0) by (eapply prime_candidate_mod_nonzero; eauto; right; right; right; right; reflexivity).
      lia.
  }
  destruct Hnp as [H2 [H3 [H5 [H13 H89]]]].
  eapply pf_state_nonprime_step; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  left.
  intros.
  pre_process.
  repeat split; try assumption; try lia.
  - apply proof_of_prime_fib_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_prime_fib_return_wit_1_split_goal_1 : prime_fib_return_wit_1_split_goal_1.
Proof.
  pre_process.
  eapply pf_state_prime_return; eauto.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  left.
  intros.
  pre_process.
  repeat split; try assumption; try lia.
  - apply proof_of_prime_fib_return_wit_1_split_goal_1.
Qed.
