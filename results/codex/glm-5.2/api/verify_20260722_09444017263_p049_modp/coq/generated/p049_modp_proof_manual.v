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
From SimpleC.EE.CAV.verify_20260722_09444017263_p049_modp Require Import p049_modp_goal.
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
  pre_process. entailer!.
  rewrite Z.pow_0_r. symmetry. apply Z.rem_small. lia.
Qed.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  pre_process. entailer!.
  + subst out.
    assert (Hexp : 2 ^ (i + 1) = 2 ^ i * 2).
    { change (i + 1) with (Z.succ i). rewrite Z.pow_succ_r; [ ring | lia ]. }
    rewrite Hexp.
    apply Z.mul_rem_idemp_l. lia.
  + pose proof (Z.rem_bound_pos (out * 2) p_pre ltac:(lia) ltac:(lia)) as Hb.
    lia.
  + pose proof (Z.rem_bound_pos (out * 2) p_pre ltac:(lia) ltac:(lia)) as Hb2.
    lia.
Qed.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  pre_process. entailer!.
  unfold problem_49_spec.
  intros [Hn Hp].
  assert (i = n_pre) by lia.
  subst n_pre.
  subst out.
  apply Z.rem_mod_nonneg.
  - apply Z.pow_nonneg. lia.
  - lia.
Qed.
