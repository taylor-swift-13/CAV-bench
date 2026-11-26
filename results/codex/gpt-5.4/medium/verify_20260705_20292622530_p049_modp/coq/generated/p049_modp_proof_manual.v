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
From SimpleC.EE.CAV.verify_20260705_20292622530_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260705_20292622530_p049_modp Require Import p049_modp_proof_auto.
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
  assert (0 <= out < p_pre) as Hout.
  {
    assert (0 <= Z.rem (2 ^ i) p_pre < p_pre) as Hmod.
    { apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]. }
    rewrite PreH4.
    exact Hmod.
  }
  entailer!.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  assert (0 <= out < p_pre) as Hout.
  {
    assert (0 <= Z.rem (2 ^ i) p_pre < p_pre) as Hmod.
    { apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]. }
    rewrite PreH4.
    exact Hmod.
  }
  entailer!.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  pre_process.
  assert (0 <= out < p_pre) as Hout.
  {
    assert (0 <= Z.rem (2 ^ i) p_pre < p_pre) as Hmod.
    { apply Z.rem_bound_pos; [apply Z.pow_nonneg; lia | lia]. }
    rewrite PreH4.
    exact Hmod.
  }
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  assert (1 = Z.rem (2 ^ 0) p_pre) as Hpow.
  { replace (2 ^ 0) with 1 by reflexivity. rewrite Z.rem_small; lia. }
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  left.
  pre_process.
  assert (1 = Z.rem (2 ^ 0) p_pre) as Hpow.
  { replace (2 ^ 0) with 1 by reflexivity. rewrite Z.rem_small; lia. }
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  assert (Z.rem (out * 2) p_pre = Z.rem (2 ^ (i + 1)) p_pre) as Hstep.
  {
    rewrite PreH4.
    rewrite Z.mul_rem_idemp_l by lia.
    rewrite Z.pow_add_r by lia.
    simpl.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  left.
  pre_process.
  assert (Z.rem (out * 2) p_pre = Z.rem (2 ^ (i + 1)) p_pre) as Hstep.
  {
    rewrite PreH4.
    rewrite Z.mul_rem_idemp_l by lia.
    rewrite Z.pow_add_r by lia.
    simpl.
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  assert (problem_49_spec n_pre p_pre out) as Hret.
  {
    unfold problem_49_spec.
    intros _.
    assert (i = n_pre) by lia.
    subst i.
    rewrite PreH4.
    rewrite Z.rem_mod_nonneg.
    reflexivity.
    apply Z.pow_nonneg; lia.
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  left.
  pre_process.
  assert (problem_49_spec n_pre p_pre out) as Hret.
  {
    unfold problem_49_spec.
    intros _.
    assert (i = n_pre) by lia.
    subst i.
    rewrite PreH4.
    rewrite Z.rem_mod_nonneg.
    reflexivity.
    apply Z.pow_nonneg; lia.
    lia.
  }
  entailer!.
Qed.
