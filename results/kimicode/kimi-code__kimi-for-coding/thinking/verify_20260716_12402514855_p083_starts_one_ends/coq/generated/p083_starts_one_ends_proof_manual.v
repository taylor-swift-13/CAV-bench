Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260716_12402514855_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
From SimpleC.EE.CAV.verify_20260716_12402514855_p083_starts_one_ends Require Import p083_starts_one_ends_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Ltac solve_spec_z :=
  unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z in *;
  simpl in *; try lia; auto.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  unfold starts_one_ends_safety_wit_8; left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z in PreH6.
    assert (Hi_pos : (0 < Z.to_nat i)%nat) by lia.
    apply PreH6 in Hi_pos.
    destruct Hi_pos as [[Heq1 Heq2] | [Hgt Heq]].
    + exfalso. lia.
    + assert (Houtpos : 0 <= out)
        by (destruct out as [| p | p]; try lia;
            simpl in Heq;
            assert (Hpos : (0 < 18 * Nat.pow 10 (Z.to_nat i - 2))%nat)
              by (apply Nat.mul_pos_pos; [lia | apply Nat.pow_lower_bound; lia]);
            lia).
      assert (HnZ : out = 18 * 10 ^ (i - 2)).
      { assert (Hk : (Z.to_nat i - 2)%nat = Z.to_nat (i - 2)) by (rewrite Z2Nat.inj_sub; lia).
        rewrite Hk in Heq.
        assert (HnZ_nat : out = Z.of_nat (18 * Nat.pow 10 (Z.to_nat (i - 2)))).
        { assert (Hid : out = Z.of_nat (Z.to_nat out)) by (symmetry; apply Z2Nat.id; lia).
          rewrite Hid at 1. f_equal. exact Heq. }
        rewrite HnZ_nat.
        rewrite (Nat2Z.inj_mul 18 (Nat.pow 10 (Z.to_nat (i - 2)))).
        rewrite (Nat2Z.inj_pow 10 (Z.to_nat (i - 2))).
        change (Z.of_nat 18) with 18.
        change (Z.of_nat 10) with 10.
        rewrite Z2Nat.id by lia.
        reflexivity. }
      rewrite HnZ.
      assert (Hpow : 10 ^ (i - 2) <= 10 ^ 6).
      { apply Z.pow_le_mono_r; lia. }
      assert (Hbound : 18 * 10 ^ (i - 2) * 10 <= 18 * 10 ^ 6 * 10).
      { apply Z.mul_le_mono_nonneg_r; [lia | apply Z.mul_le_mono_nonneg_l; [lia | exact Hpow]]. }
      assert (Hrhs : 18 * 10 ^ 6 * 10 = 180000000) by reflexivity.
      rewrite Hrhs in Hbound.
      lia.
  - dump_pre_spatial.
    unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z in PreH6.
    assert (Hi_pos : (0 < Z.to_nat i)%nat) by lia.
    apply PreH6 in Hi_pos.
    destruct Hi_pos as [[Heq1 Heq2] | [Hgt Heq]].
    + assert (Houtpos : 0 <= out)
        by (destruct out as [| p | p]; try lia; simpl in Heq2; discriminate Heq2).
      replace 1%nat with (Z.to_nat 1) in Heq2 by reflexivity.
      apply Z2Nat.inj in Heq2; try lia.
    + assert (Houtpos : 0 <= out)
        by (destruct out as [| p | p]; try lia;
            simpl in Heq;
            assert (Hpos : (0 < 18 * Nat.pow 10 (Z.to_nat i - 2))%nat)
              by (apply Nat.mul_pos_pos; [lia | apply Nat.pow_lower_bound; lia]);
            lia).
      assert (HnZ : out = 18 * 10 ^ (i - 2)).
      { assert (Hk : (Z.to_nat i - 2)%nat = Z.to_nat (i - 2)) by (rewrite Z2Nat.inj_sub; lia).
        rewrite Hk in Heq.
        assert (HnZ_nat : out = Z.of_nat (18 * Nat.pow 10 (Z.to_nat (i - 2)))).
        { assert (Hid : out = Z.of_nat (Z.to_nat out)) by (symmetry; apply Z2Nat.id; lia).
          rewrite Hid at 1. f_equal. exact Heq. }
        rewrite HnZ_nat.
        rewrite (Nat2Z.inj_mul 18 (Nat.pow 10 (Z.to_nat (i - 2)))).
        rewrite (Nat2Z.inj_pow 10 (Z.to_nat (i - 2))).
        change (Z.of_nat 18) with 18.
        change (Z.of_nat 10) with 10.
        rewrite Z2Nat.id by lia.
        reflexivity. }
      rewrite HnZ.
      assert (Hpow : 0 <= 10 ^ (i - 2)) by (apply Z.pow_nonneg; lia).
      nia.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_1 : starts_one_ends_entail_wit_1.
Proof.
  unfold starts_one_ends_entail_wit_1; left.
  pre_process. entailer!. all: solve_spec_z.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  unfold starts_one_ends_entail_wit_2; left.
  pre_process.
  assert (Hk : (Z.to_nat i - 2)%nat = Z.to_nat (i - 2)) by (rewrite Z2Nat.inj_sub; lia).
  assert (Houtpos : 0 <= out).
  { unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z in PreH6.
    assert (Hi_pos : (0 < Z.to_nat i)%nat) by lia.
    apply PreH6 in Hi_pos.
    destruct Hi_pos as [[Heq1 Heq2] | [Hgt Heq]].
    - exfalso. lia.
    - rewrite Hk in Heq.
      destruct out as [| p | p]; try lia;
      simpl in Heq;
      assert (Hpos : (0 < 18 * Nat.pow 10 (Z.to_nat (i - 2)))%nat)
        by (apply Nat.mul_pos_pos; [lia | apply Nat.pow_lower_bound; lia]);
      lia. }
  assert (Heq_nat : (Z.to_nat out = 18 * Nat.pow 10 (Z.to_nat (i - 2)))%nat).
  { unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z in PreH6.
    assert (Hi_pos : (0 < Z.to_nat i)%nat) by lia.
    apply PreH6 in Hi_pos.
    destruct Hi_pos as [[Heq1 Heq2] | [Hgt Heq]].
    - exfalso. lia.
    - rewrite Hk in Heq. exact Heq. }
  assert (HnZ : out = 18 * 10 ^ (i - 2)).
  { assert (HnZ_nat : out = Z.of_nat (18 * Nat.pow 10 (Z.to_nat (i - 2)))).
    { assert (Hid : out = Z.of_nat (Z.to_nat out)) by (symmetry; apply Z2Nat.id; lia).
      rewrite Hid at 1. f_equal. exact Heq_nat. }
    rewrite HnZ_nat.
    rewrite (Nat2Z.inj_mul 18 (Nat.pow 10 (Z.to_nat (i - 2)))).
    rewrite (Nat2Z.inj_pow 10 (Z.to_nat (i - 2))).
    change (Z.of_nat 18) with 18.
    change (Z.of_nat 10) with 10.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  entailer!.
  - rewrite HnZ.
    assert (Hpow : 10 ^ (i - 2) <= 10 ^ 6).
    { apply Z.pow_le_mono_r; lia. }
    assert (Hbound : 18 * 10 ^ (i - 2) * 10 <= 18 * 10 ^ 6 * 10).
    { apply Z.mul_le_mono_nonneg_r; [lia | apply Z.mul_le_mono_nonneg_l; [lia | exact Hpow]]. }
    assert (Hrhs : 18 * 10 ^ 6 * 10 = 180000000) by reflexivity.
    rewrite Hrhs in Hbound.
    lia.
  - unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z.
    intros Hpos.
    right. split; [lia |].
    rewrite (Z2Nat.inj_mul out 10) by lia.
    change (Z.to_nat 10) with 10%nat.
    rewrite Heq_nat.
    assert (Hexp : (Z.to_nat (i + 1) - 2 = S (Z.to_nat (i - 2)))%nat).
    { assert (Hadd : Z.to_nat (i + 1) = (Z.to_nat i + 1)%nat) by (rewrite Z2Nat.inj_add; lia).
      assert (Hsub : Z.to_nat (i - 2) = (Z.to_nat i - 2)%nat) by (rewrite Z2Nat.inj_sub; lia).
      lia. }
    rewrite Hexp.
    rewrite (Nat.pow_succ_r' 10 (Z.to_nat (i - 2))).
    rewrite <- Nat.mul_assoc.
    rewrite (Nat.mul_comm (Nat.pow 10 (Z.to_nat (i - 2))) 10).
    rewrite Nat.mul_assoc.
    reflexivity.
  all: lia.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  unfold starts_one_ends_return_wit_1; left.
  pre_process. entailer!.
  all: try (assert (i = n_pre) by lia; subst; auto).
  all: try lia.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  unfold starts_one_ends_return_wit_2; left.
  pre_process. entailer!. all: solve_spec_z.
Qed.
