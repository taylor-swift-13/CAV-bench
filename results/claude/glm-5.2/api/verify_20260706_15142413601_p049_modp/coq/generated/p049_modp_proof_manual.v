Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260706_15142413601_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260706_15142413601_p049_modp Require Import p049_modp_proof_auto.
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
  unfold problem_49_pre in PreH5.
  destruct PreH5 as [Hn_pre Hp_pre].
  assert (Hmod : 0 <= out < p_pre).
  { rewrite PreH4. apply Z.rem_bound_pos; lia. }
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  unfold problem_49_pre in PreH5.
  destruct PreH5 as [Hn_pre Hp_pre].
  assert (Hmod : 0 <= out < p_pre).
  { rewrite PreH4. apply Z.rem_bound_pos; lia. }
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  aggressive_pre_process.
  unfold problem_49_pre in PreH5.
  destruct PreH5 as [Hn_pre Hp_pre].
  assert (Hmod : 0 <= out < p_pre).
  { rewrite PreH4. apply Z.rem_bound_pos; lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  rewrite Z.pow_0_r.
  symmetry.
  apply Z.rem_small.
  lia.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  aggressive_pre_process.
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
  unfold problem_49_pre in PreH5.
  destruct PreH5 as [Hn_pre Hp_pre].
  dump_pre_spatial.
  rewrite PreH4.
  replace (2 ^ (i + 1)) with ((2 ^ i) * 2).
  2: { assert (H1 : 2 ^ (i + 1) = 2 * 2 ^ i).
      { replace (i + 1) with (Z.succ i) by lia.
        apply Z.pow_succ_r. assumption. }
      rewrite H1. ring. }
  assert (H1 : Z.rem (2 ^ i * 2) p_pre = Z.rem (Z.rem (2 ^ i) p_pre * Z.rem 2 p_pre) p_pre) by (apply Z.mul_rem; lia).
  assert (H2 : Z.rem (Z.rem (2 ^ i) p_pre * 2) p_pre = Z.rem (Z.rem (Z.rem (2 ^ i) p_pre) p_pre * Z.rem 2 p_pre) p_pre) by (apply Z.mul_rem; lia).
  rewrite Z.rem_rem in H2 by lia.
  rewrite H1, H2.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  aggressive_pre_process.
  unfold problem_49_pre in PreH5.
  destruct PreH5 as [Hn_pre Hp_pre].
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    rewrite PreH4.
    replace (2 ^ (i + 1)) with ((2 ^ i) * 2).
    2: { assert (H1 : 2 ^ (i + 1) = 2 * 2 ^ i).
        { replace (i + 1) with (Z.succ i) by lia.
          apply Z.pow_succ_r. assumption. }
        rewrite H1. ring. }
    assert (H1 : Z.rem (2 ^ i * 2) p_pre = Z.rem (Z.rem (2 ^ i) p_pre * Z.rem 2 p_pre) p_pre) by (apply Z.mul_rem; lia).
    assert (H2 : Z.rem (Z.rem (2 ^ i) p_pre * 2) p_pre = Z.rem (Z.rem (Z.rem (2 ^ i) p_pre) p_pre * Z.rem 2 p_pre) p_pre) by (apply Z.mul_rem; lia).
    rewrite Z.rem_rem in H2 by lia.
    rewrite H1, H2.
    reflexivity.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold problem_49_spec.
  intros [Hn Hp].
  assert (Hi : i = n_pre) by lia.
  subst i.
  exact PreH4.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  aggressive_pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_49_spec.
    intros [Hn Hp].
    assert (Hi : i = n_pre) by lia.
    subst i.
    exact PreH4.
Qed.
