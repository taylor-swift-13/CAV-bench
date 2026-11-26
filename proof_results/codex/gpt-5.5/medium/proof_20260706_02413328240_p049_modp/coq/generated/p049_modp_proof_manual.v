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
From SimpleC.EE.CAV.proof_20260706_02413328240_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.proof_20260706_02413328240_p049_modp Require Import p049_modp_proof_auto.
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
  dump_pre_spatial.
  rewrite PreH4.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
  destruct H as [Hlo Hlt].
  eapply Z.le_trans.
  - apply Z.mul_le_mono_nonneg_r.
    + lia.
    + apply Z.lt_le_incl; exact Hlt.
  - exact PreH9.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite PreH4.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
  destruct H as [Hlo _].
  eapply Z.le_trans.
  - instantiate (1 := 0); lia.
  - apply Z.mul_nonneg_nonneg.
    + exact Hlo.
    + lia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite PreH4.
    pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
    destruct H as [Hlo Hlt].
    eapply Z.le_trans.
    + apply Z.mul_le_mono_nonneg_r.
      * lia.
      * apply Z.lt_le_incl; exact Hlt.
    + exact PreH9.
  - dump_pre_spatial.
    rewrite PreH4.
    pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
    destruct H as [Hlo _].
    eapply Z.le_trans.
    + instantiate (1 := 0); lia.
    + apply Z.mul_nonneg_nonneg.
      * exact Hlo.
      * lia.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  replace (2 ^ 0) with 1 by reflexivity.
  rewrite Z.rem_small; lia.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    replace (2 ^ 0) with 1 by reflexivity.
    rewrite Z.rem_small; lia.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite PreH4.
  replace (2 ^ (i + 1)) with (2 ^ i * 2).
  - rewrite Z.mul_rem_idemp_l by lia.
    reflexivity.
  - rewrite <- (Z.pow_1_r 2) at 2.
    rewrite <- Z.pow_add_r by lia.
    f_equal; lia.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    rewrite PreH4.
    replace (2 ^ (i + 1)) with (2 ^ i * 2).
    + rewrite Z.mul_rem_idemp_l by lia.
      reflexivity.
    + rewrite <- (Z.pow_1_r 2) at 2.
      rewrite <- Z.pow_add_r by lia.
      f_equal; lia.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_49_spec.
  intros _.
  replace i with n_pre in PreH4 by lia.
  rewrite PreH4.
  apply Z.rem_mod_nonneg; lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_49_spec.
    intros _.
    replace i with n_pre in PreH4 by lia.
    rewrite PreH4.
    apply Z.rem_mod_nonneg; lia.
Qed.
