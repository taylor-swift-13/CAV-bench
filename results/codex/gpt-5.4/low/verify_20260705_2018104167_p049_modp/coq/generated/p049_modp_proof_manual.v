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
From SimpleC.EE.CAV.verify_20260705_2018104167_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260705_2018104167_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_modp_safety_wit_5_split_goal_1 : modp_safety_wit_5_split_goal_1.
Proof.
  unfold modp_safety_wit_5_split_goal_1.
  intros p_pre n_pre out i Hi H0i Hile Heq Hpre Hn0 Hnmax Hp2 Hpmul.
  unfold SeparationLogic.naive_C_Rules.derivable1, SeparationLogic.naive_C_Rules.coq_prop; intros.
  subst out.
  rewrite Z.rem_mod_nonneg by (try lia; apply Z.pow_nonneg; lia).
  pose proof (Z_mod_lt (2 ^ i) p_pre ltac:(lia)) as Hmod.
  destruct Hmod as [_ Hlt].
  assert ((2 ^ i mod p_pre) * 2 <= (p_pre - 1) * 2) as Hbound by lia.
  replace ((p_pre - 1) * 2) with (p_pre * 2 - 2) in Hbound by ring.
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof.
  unfold modp_safety_wit_5_split_goal_2.
  intros p_pre n_pre out i Hi H0i Hile Heq Hpre Hn0 Hnmax Hp2 Hpmul.
  unfold SeparationLogic.naive_C_Rules.derivable1, SeparationLogic.naive_C_Rules.coq_prop; intros.
  subst out.
  rewrite Z.rem_mod_nonneg by (try lia; apply Z.pow_nonneg; lia).
  pose proof (Z_mod_lt (2 ^ i) p_pre ltac:(lia)) as Hmod.
  destruct Hmod as [Hge _].
  lia.
Qed.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  left.
  pre_process_default.
  split.
  - unfold SeparationLogic.naive_C_Rules.coq_prop.
    subst out.
    rewrite Z.rem_mod_nonneg by (try lia; apply Z.pow_nonneg; lia).
    pose proof (Z_mod_lt (2 ^ i) p_pre ltac:(lia)) as Hmod.
    destruct Hmod as [_ Hlt].
    assert ((2 ^ i mod p_pre) * 2 <= (p_pre - 1) * 2) as Hbound by lia.
    replace ((p_pre - 1) * 2) with (p_pre * 2 - 2) in Hbound by ring.
    lia.
  - unfold SeparationLogic.naive_C_Rules.coq_prop.
    subst out.
    rewrite Z.rem_mod_nonneg by (try lia; apply Z.pow_nonneg; lia).
    pose proof (Z_mod_lt (2 ^ i) p_pre ltac:(lia)) as Hmod.
    destruct Hmod as [Hge _].
    lia.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof.
  unfold modp_entail_wit_1_split_goal_1.
  intros p_pre n_pre ? ? ? ? ?.
  unfold SeparationLogic.naive_C_Rules.derivable1, SeparationLogic.naive_C_Rules.coq_prop; intros.
  rewrite Z.pow_0_r.
  rewrite Z.rem_small by lia.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  pre_process_default.
  split.
  - unfold SeparationLogic.naive_C_Rules.coq_prop.
    rewrite Z.pow_0_r.
    rewrite Z.rem_small by lia.
    reflexivity.
  - entailer!.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof.
  unfold modp_entail_wit_2_split_goal_1.
  intros p_pre n_pre out i ? ? ? ? ? ? ? ? ?.
  unfold SeparationLogic.naive_C_Rules.derivable1, SeparationLogic.naive_C_Rules.coq_prop; intros.
  subst out.
  assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
  assert (0 <= Z.rem (2 ^ i) p_pre) as Hrem by (apply Z.rem_nonneg; lia).
  rewrite Z.rem_mod_nonneg with (a := Z.rem (2 ^ i) p_pre * 2) (b := p_pre) by lia.
  rewrite Z.rem_mod_nonneg with (a := 2 ^ i) (b := p_pre) by lia.
  rewrite Z.rem_mod_nonneg with (a := 2 ^ (i + 1)) (b := p_pre) by (try lia; apply Z.pow_nonneg; lia).
  rewrite <- Z.mul_mod_idemp_l by lia.
  rewrite Z.mod_mod by lia.
  rewrite Z.mul_comm.
  rewrite Z.mul_mod_idemp_r by lia.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z.pow_succ_r by lia.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process_default.
  split.
  - unfold SeparationLogic.naive_C_Rules.coq_prop.
    subst out.
    assert (0 <= 2 ^ i) as Hpow by (apply Z.pow_nonneg; lia).
    assert (0 <= Z.rem (2 ^ i) p_pre) as Hrem by (apply Z.rem_nonneg; lia).
    rewrite Z.rem_mod_nonneg with (a := Z.rem (2 ^ i) p_pre * 2) (b := p_pre) by lia.
    rewrite Z.rem_mod_nonneg with (a := 2 ^ i) (b := p_pre) by lia.
    rewrite Z.rem_mod_nonneg with (a := 2 ^ (i + 1)) (b := p_pre) by (try lia; apply Z.pow_nonneg; lia).
    rewrite <- Z.mul_mod_idemp_l by lia.
    rewrite Z.mod_mod by lia.
    rewrite Z.mul_comm.
    rewrite Z.mul_mod_idemp_r by lia.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    reflexivity.
  - entailer!.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof.
  unfold modp_return_wit_1_split_goal_1.
  intros p_pre n_pre out i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9.
  unfold SeparationLogic.naive_C_Rules.derivable1, SeparationLogic.naive_C_Rules.coq_prop; intros.
  unfold p049_modp.problem_49_spec.
  assert (i = n_pre) by lia.
  subst i.
  intros.
  rewrite Z.rem_mod_nonneg with (a := 2 ^ n_pre) (b := p_pre) in PreH4 by (try lia; apply Z.pow_nonneg; lia).
  exact PreH4.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  left.
  pre_process_default.
  split.
  - unfold SeparationLogic.naive_C_Rules.coq_prop.
    unfold p049_modp.problem_49_spec.
    intros.
    assert (i = n_pre) by lia.
    subst i.
    rewrite Z.rem_mod_nonneg with (a := 2 ^ n_pre) (b := p_pre) in PreH4 by (try lia; apply Z.pow_nonneg; lia).
    exact PreH4.
  - entailer!.
Qed.
