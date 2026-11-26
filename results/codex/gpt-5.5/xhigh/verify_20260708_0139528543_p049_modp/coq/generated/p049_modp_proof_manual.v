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
From SimpleC.EE.CAV.verify_20260708_0139528543_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260708_0139528543_p049_modp Require Import p049_modp_proof_auto.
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
  - unfold derivable1; simpl; intros; tauto.
  - dump_pre_spatial.
    assert (Z.rem (2 ^ 0) p_pre = 1) as Hmod.
    { rewrite Z.pow_0_r.
      apply Z.rem_small; lia. }
    symmetry; exact Hmod.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - unfold derivable1; simpl; intros; tauto.
  - split_pures.
    + dump_pre_spatial.
      rewrite PreH8.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia.
      rewrite Z.mul_rem_idemp_l by lia.
      replace (2 * 2 ^ i) with (2 ^ i * 2) by ring.
      reflexivity.
    + dump_pre_spatial.
      apply Z.rem_bound_pos; lia.
    + dump_pre_spatial.
      apply Z.rem_bound_pos; lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - unfold derivable1; simpl; intros; tauto.
  - dump_pre_spatial.
    unfold problem_49_spec.
    intros _.
    assert (i = n_pre) by lia.
    subst i.
    rewrite PreH8.
    apply Z.rem_mod_nonneg.
    + apply Z.pow_nonneg; lia.
    + lia.
Qed.
