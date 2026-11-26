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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260706_222909v_p049_modp Require Import p049_modp_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_p049_modp_entail_wit_1 : p049_modp_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold pow2_mod.
  rewrite Z.pow_0_r.
  symmetry.
  apply Z.mod_small.
  lia.
Qed.

Lemma proof_of_p049_modp_entail_wit_2 : p049_modp_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - assert (Hmod : 0 <= Z.rem (out * 2) p_pre < p_pre).
    { apply Z.rem_bound_pos; lia. }
    assert (Hcast : signed_last_nbits (Z.rem (out * 2) p_pre) 32 = Z.rem (out * 2) p_pre).
    {
      symmetry.
      apply Int_signed_eq.
      change Int.min_signed with (-2147483648).
      change Int.max_signed with 2147483647.
      lia.
    }
    change (signed_last_nbits (Z.rem (out * 2) p_pre) 32 = pow2_mod (i + 1) p_pre).
    rewrite Hcast.
    rewrite Z.rem_mod_nonneg by lia.
    unfold pow2_mod in *.
    rewrite PreH10.
    rewrite Z.mul_mod_idemp_l by lia.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_comm.
    reflexivity.
  - assert (Hmod : 0 <= Z.rem (out * 2) p_pre < p_pre).
    { apply Z.rem_bound_pos; lia. }
    assert (Hcast : signed_last_nbits (Z.rem (out * 2) p_pre) 32 = Z.rem (out * 2) p_pre).
    {
      symmetry.
      apply Int_signed_eq.
      change Int.min_signed with (-2147483648).
      change Int.max_signed with 2147483647.
      lia.
    }
    change (signed_last_nbits (Z.rem (out * 2) p_pre) 32 < p_pre).
    rewrite Hcast.
    lia.
  - assert (Hmod : 0 <= Z.rem (out * 2) p_pre < p_pre).
    { apply Z.rem_bound_pos; lia. }
    assert (Hcast : signed_last_nbits (Z.rem (out * 2) p_pre) 32 = Z.rem (out * 2) p_pre).
    {
      symmetry.
      apply Int_signed_eq.
      change Int.min_signed with (-2147483648).
      change Int.max_signed with 2147483647.
      lia.
    }
    change (0 <= signed_last_nbits (Z.rem (out * 2) p_pre) 32).
    rewrite Hcast.
    lia.
Qed.

Lemma proof_of_p049_modp_return_wit_1 : p049_modp_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  subst.
  assert (i = n_pre) by lia.
  subst.
  reflexivity.
Qed.
