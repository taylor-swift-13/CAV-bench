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
From SimpleC.EE.CAV.proof_20260706_19195220111_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.proof_20260706_19195220111_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import coins_49.
Local Open Scope sac.

Lemma proof_of_modp_safety_wit_5_split_goal_1 : modp_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  subst out.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)) as Hrem.
  assert (Z.rem (2 ^ i) p_pre * 2 < p_pre * 2) by nia.
  apply Z.lt_le_incl.
  eapply Z.lt_le_trans; eauto.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  entailer!.
  subst out.
  pose proof (Z.rem_nonneg (2 ^ i) p_pre ltac:(lia) ltac:(apply Z.pow_nonneg; lia)).
  nia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  - subst out.
    pose proof (Z.rem_nonneg (2 ^ i) p_pre ltac:(lia) ltac:(apply Z.pow_nonneg; lia)).
    nia.
  - subst out.
    pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)) as Hrem.
    assert (Z.rem (2 ^ i) p_pre * 2 < p_pre * 2) by nia.
    apply Z.lt_le_incl.
    eapply Z.lt_le_trans; eauto.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite Z.pow_0_r.
  symmetry.
  apply Z.rem_1_l.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  rewrite Z.pow_0_r.
  symmetry.
  apply Z.rem_1_l.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  subst out.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_comm.
  apply Z.mul_rem_idemp_r.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  subst out.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_comm.
  apply Z.mul_rem_idemp_r.
  lia.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_49_spec.
  intros _.
  assert (i = n_pre) by lia.
  subst i.
  rewrite <- Z.rem_mod_nonneg.
  - exact PreH4.
  - apply Z.pow_nonneg. lia.
  - lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold problem_49_spec.
  intros _.
  assert (i = n_pre) by lia.
  subst i.
  rewrite <- Z.rem_mod_nonneg.
  - exact PreH4.
  - apply Z.pow_nonneg. lia.
  - lia.
Qed.
