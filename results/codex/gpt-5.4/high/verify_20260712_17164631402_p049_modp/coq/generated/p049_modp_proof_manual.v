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
From SimpleC.EE.CAV.verify_20260712_17164631402_p049_modp Require Import p049_modp_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - dump_pre_spatial.
    unfold problem_49_spec.
    intro Hpre.
    rewrite Z.pow_0_r by lia.
    symmetry.
    apply Z.mod_small.
    lia.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - entailer!.
  - dump_pre_spatial.
    unfold problem_49_spec in PreH10 |- *.
    intro Hpre.
    destruct Hpre as [_ Hp_pos].
    rewrite Z.rem_mod_nonneg by lia.
    assert (Hout : out = 2 ^ i mod p_pre).
    { apply PreH10. lia. }
    assert (Hpow : 2 ^ (i + 1) = 2 * 2 ^ i).
    {
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia.
      ring.
    }
    rewrite Z.mul_comm.
    rewrite Hout.
    assert (Heq : (2 * (2 ^ i mod p_pre)) mod p_pre = (2 * 2 ^ i) mod p_pre).
    { apply Zmult_mod_idemp_r. }
    rewrite Heq.
    rewrite Hpow.
    reflexivity.
  - dump_pre_spatial.
    rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound (out * 2) p_pre) as Hmod.
    lia.
  - dump_pre_spatial.
    rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound (out * 2) p_pre) as Hmod.
    lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - dump_pre_spatial.
    unfold problem_49_spec in PreH10 |- *.
    intro Hpre.
    destruct Hpre as [_ Hp_pos].
    assert (Hi : i = n_pre) by lia.
    subst i.
    apply PreH10.
    lia.
Qed.
