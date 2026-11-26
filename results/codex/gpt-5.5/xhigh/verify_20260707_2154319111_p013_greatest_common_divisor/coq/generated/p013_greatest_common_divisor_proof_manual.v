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
From SimpleC.EE.CAV.verify_20260707_2154319111_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260707_2154319111_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos_pos b a ltac:(lia) ltac:(lia)) as Hrem_bound.
      lia.
    + dump_pre_spatial.
      rewrite Z.gcd_rem by lia.
      exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos_pos a b ltac:(lia) ltac:(lia)) as Hrem_bound.
      lia.
    + dump_pre_spatial.
      rewrite Z.gcd_rem by lia.
      rewrite Z.gcd_comm.
      exact PreH3.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (Ha_div_b : (a | b)).
    { apply Z.rem_divide; [lia | exact PreH1]. }
    assert (Hgcd_ab : Zgcd a b = a).
    { apply Z.divide_gcd_iff; [lia | exact Ha_div_b]. }
    rewrite Hgcd_ab in PreH3.
    symmetry in PreH3.
    unfold problem_13_spec.
    split.
    + apply Znumtheory.Zdivide_mod.
      rewrite <- PreH3.
      apply Z.gcd_divide_l.
    + split.
      * apply Znumtheory.Zdivide_mod.
        rewrite <- PreH3.
        apply Z.gcd_divide_r.
      * intros x Hx_a Hx_b Hx_pos.
        apply Z.divide_pos_le.
        -- lia.
        -- rewrite <- PreH3.
           apply Z.gcd_greatest.
           ++ apply Z.mod_divide; [lia | exact Hx_a].
           ++ apply Z.mod_divide; [lia | exact Hx_b].
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (Hb_div_a : (b | a)).
    { apply Z.rem_divide; [lia | exact PreH1]. }
    assert (Hgcd_ab : Zgcd a b = b).
    { rewrite Z.gcd_comm.
      apply Z.divide_gcd_iff; [lia | exact Hb_div_a]. }
    rewrite Hgcd_ab in PreH3.
    symmetry in PreH3.
    unfold problem_13_spec.
    split.
    + apply Znumtheory.Zdivide_mod.
      rewrite <- PreH3.
      apply Z.gcd_divide_l.
    + split.
      * apply Znumtheory.Zdivide_mod.
        rewrite <- PreH3.
        apply Z.gcd_divide_r.
      * intros x Hx_a Hx_b Hx_pos.
        apply Z.divide_pos_le.
        -- lia.
        -- rewrite <- PreH3.
           apply Z.gcd_greatest.
           ++ apply Z.mod_divide; [lia | exact Hx_a].
           ++ apply Z.mod_divide; [lia | exact Hx_b].
Qed.
