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
From SimpleC.EE.CAV.verify_20260705_2231097166_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260705_2231097166_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_modp_safety_wit_5_split_goal_1 : modp_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  subst out.
  split_pures.
  dump_pre_spatial.
  assert (0 < p_pre) as Hpos by lia.
  assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hpos).
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  subst out.
  split_pures.
  dump_pre_spatial.
  assert (0 < p_pre) as Hpos by lia.
  assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hpos).
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  pre_process.
  subst out.
  split_pures.
  - dump_pre_spatial.
    assert (0 < p_pre) as Hpos by lia.
    assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
    pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hpos).
    lia.
  - dump_pre_spatial.
    assert (0 < p_pre) as Hpos by lia.
    assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
    pose proof (Z.rem_bound_pos (2 ^ i) p_pre Hpow Hpos).
    lia.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  split_pures.
  dump_pre_spatial.
  rewrite Z.pow_0_r.
  symmetry.
  apply Z.rem_small.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    rewrite Z.pow_0_r.
    symmetry.
    apply Z.rem_small.
    lia.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  subst out.
  split_pures.
  dump_pre_spatial.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_rem_idemp_l by lia.
  replace (2 * 2 ^ i) with (2 ^ i * 2) by ring.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process.
  subst out.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_rem_idemp_l by lia.
    replace (2 * 2 ^ i) with (2 ^ i * 2) by ring.
    reflexivity.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  split_pures.
  dump_pre_spatial.
  unfold problem_49_spec.
  intros _.
  replace i with n_pre in PreH4 by lia.
  assert (0 < 2 ^ n_pre) as Hpowpos by (apply Z.pow_pos_nonneg; lia).
  rewrite Z.rem_mod in PreH4 by lia.
  rewrite Z.sgn_pos in PreH4 by exact Hpowpos.
  rewrite !Z.abs_eq in PreH4 by lia.
  rewrite Z.mul_1_l in PreH4.
  exact PreH4.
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
    assert (0 < 2 ^ n_pre) as Hpowpos by (apply Z.pow_pos_nonneg; lia).
    rewrite Z.rem_mod in PreH4 by lia.
    rewrite Z.sgn_pos in PreH4 by exact Hpowpos.
    rewrite !Z.abs_eq in PreH4 by lia.
    rewrite Z.mul_1_l in PreH4.
    exact PreH4.
Qed.
