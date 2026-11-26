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
From SimpleC.EE.CAV.verify_20260718_03550216204_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite PreH6.
      replace (i + 1 - 2) with (i - 2 + 1) by lia.
      rewrite Z.pow_add_r by lia.
      change (10 ^ 1) with 10.
      ring.
    + dump_pre_spatial. nia.
    + dump_pre_spatial.
      replace (out * 10) with (18 * (10 ^ (i - 1))).
      * replace 180000000 with (18 * (10 ^ 7)) by (vm_compute; reflexivity).
        assert (Hpow : 10 ^ (i - 1) <= 10 ^ 7).
        { apply Z.pow_le_mono_r; lia. }
        assert (Hmul : 18 * (10 ^ (i - 1)) <= 18 * (10 ^ 7)).
        { apply Z.mul_le_mono_nonneg_l; lia. }
        exact Hmul.
      * rewrite PreH6.
        replace (i - 1) with (i - 2 + 1) by lia.
        rewrite Z.pow_add_r by lia.
        change (10 ^ 1) with 10.
        ring.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (i = n_pre) by lia.
    subst i.
    unfold problem_83_spec_z, problem_83_spec.
    intros _.
    right.
    split.
    + pose proof (Z2Nat.inj_le 2 n_pre ltac:(lia) ltac:(lia)) as Hle.
      apply (proj1 Hle).
      lia.
    + rewrite PreH6.
      rewrite Z2Nat.inj_mul.
      * rewrite Z2Nat.inj_pow by lia.
        rewrite Z2Nat.inj_sub by lia.
        simpl.
        reflexivity.
      * lia.
      * apply Z.pow_nonneg; lia.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst n_pre.
    unfold problem_83_spec_z, problem_83_spec.
    simpl.
    intros _.
    left.
    split.
    + reflexivity.
    + reflexivity.
Qed.
