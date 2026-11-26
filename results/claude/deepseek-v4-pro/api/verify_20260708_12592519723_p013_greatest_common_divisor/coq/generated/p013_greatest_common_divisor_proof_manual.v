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
From SimpleC.EE.CAV.verify_20260708_12592519723_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260708_12592519723_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_1 : greatest_common_divisor_entail_wit_2_1_split_goal_1.
Proof.
  pre_process.
  cancel.
  entailer!.
  assert (Hrem_ge: 0 <= Z.rem b a) by (apply Z.rem_nonneg; lia).
  apply Z.le_lteq in Hrem_ge.
  destruct Hrem_ge as [Hgt | Heq].
  - apply Z.lt_gt. exact Hgt.
  - exfalso. apply PreH1. symmetry. exact Heq.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1_split_goal_2 : greatest_common_divisor_entail_wit_2_1_split_goal_2.
Proof.
  pre_process.
  cancel.
  entailer!.
  assert (Ha0: a <> 0) by lia.
  rewrite (Z.gcd_rem b a Ha0).
  assumption.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  right.
  pre_process.
  cancel.
  entailer!.
  - assert (Ha0: a <> 0) by lia.
    rewrite (Z.gcd_rem b a Ha0).
    assumption.
  - assert (Hrem_ge: 0 <= Z.rem b a) by (apply Z.rem_nonneg; lia).
    apply Z.le_lteq in Hrem_ge.
    destruct Hrem_ge as [Hgt | Heq].
    + apply Z.lt_gt. exact Hgt.
    + exfalso. apply PreH1. symmetry. exact Heq.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_1 : greatest_common_divisor_entail_wit_2_2_split_goal_1.
Proof.
  pre_process.
  cancel.
  entailer!.
  assert (Hrem_ge: 0 <= Z.rem a b) by (apply Z.rem_nonneg; lia).
  apply Z.le_lteq in Hrem_ge.
  destruct Hrem_ge as [Hgt | Heq].
  - apply Z.lt_gt. exact Hgt.
  - exfalso. apply PreH1. symmetry. exact Heq.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2_split_goal_2 : greatest_common_divisor_entail_wit_2_2_split_goal_2.
Proof.
  pre_process.
  cancel.
  entailer!.
  assert (Hb0: b <> 0) by lia.
  rewrite (Z.gcd_rem a b Hb0).
  rewrite Z.gcd_comm.
  assumption.
Qed.

Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  right.
  pre_process.
  cancel.
  entailer!.
  - assert (Hb0: b <> 0) by lia.
    rewrite (Z.gcd_rem a b Hb0).
    rewrite Z.gcd_comm.
    assumption.
  - assert (Hrem_ge: 0 <= Z.rem a b) by (apply Z.rem_nonneg; lia).
    apply Z.le_lteq in Hrem_ge.
    destruct Hrem_ge as [Hgt | Heq].
    + apply Z.lt_gt. exact Hgt.
    + exfalso. apply PreH1. symmetry. exact Heq.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1_split_goal_1 : greatest_common_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  cancel.
  entailer!.
  unfold problem_13_spec.
  assert (Ha_pos: a > 0) by assumption.
  assert (Ha_dvd_b: (a | b)).
  {
    assert (Hrem_is_mod: Z.rem b a = b mod a) by (apply Z.rem_mod_nonneg; lia).
    rewrite Hrem_is_mod in PreH1.
    apply Z.mod_divide; lia.
  }
  assert (Hgcd_eq: Zgcd a b = a).
  {
    apply Z.le_antisymm.
    - assert (H0_lt_a: 0 < a) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le; [exact H0_lt_a |].
      apply Z.gcd_divide_l.
    - assert (H0_lt_gcd: 0 < Zgcd a b).
      {
        assert (Hgcd_ge: 0 <= Zgcd a b) by apply Z.gcd_nonneg.
        apply Z.le_lteq in Hgcd_ge.
        destruct Hgcd_ge as [Hlt | Heq].
        - exact Hlt.
        - exfalso.
          symmetry in Heq.
          apply Z.gcd_eq_0_l in Heq.
          lia.
      }
      apply Z.divide_pos_le; [exact H0_lt_gcd |].
      apply Z.gcd_greatest; [apply Z.divide_refl | assumption].
  }
  assert (Hreturn_is_gcd: Zgcd a_pre b_pre = a) by lia.
  split.
  - apply Z.mod_divide; [lia |].
    rewrite <- Hreturn_is_gcd.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia |].
      rewrite <- Hreturn_is_gcd.
      apply Z.gcd_divide_r.
    + intros x Hx_mod1 Hx_mod2 Hx_pos.
      apply Z.mod_divide in Hx_mod1; [| lia].
      apply Z.mod_divide in Hx_mod2; [| lia].
      assert (Hx_dvd_gcd: (x | Zgcd a_pre b_pre)).
      {
        apply Z.gcd_greatest; assumption.
      }
      rewrite Hreturn_is_gcd in Hx_dvd_gcd.
      assert (H0_lt_a: 0 < a) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le in Hx_dvd_gcd; [| exact H0_lt_a].
      lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  right.
  pre_process.
  cancel.
  entailer!.
  unfold problem_13_spec.
  assert (Ha_pos: a > 0) by assumption.
  assert (Ha_dvd_b: (a | b)).
  {
    assert (Hrem_is_mod: Z.rem b a = b mod a) by (apply Z.rem_mod_nonneg; lia).
    rewrite Hrem_is_mod in PreH1.
    apply Z.mod_divide; lia.
  }
  assert (Hgcd_eq: Zgcd a b = a).
  {
    apply Z.le_antisymm.
    - assert (H0_lt_a: 0 < a) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le; [exact H0_lt_a |].
      apply Z.gcd_divide_l.
    - assert (H0_lt_gcd: 0 < Zgcd a b).
      {
        assert (Hgcd_ge: 0 <= Zgcd a b) by apply Z.gcd_nonneg.
        apply Z.le_lteq in Hgcd_ge.
        destruct Hgcd_ge as [Hlt | Heq].
        - exact Hlt.
        - exfalso.
          symmetry in Heq.
          apply Z.gcd_eq_0_l in Heq.
          lia.
      }
      apply Z.divide_pos_le; [exact H0_lt_gcd |].
      apply Z.gcd_greatest; [apply Z.divide_refl | assumption].
  }
  assert (Hreturn_is_gcd: Zgcd a_pre b_pre = a) by lia.
  split.
  - apply Z.mod_divide; [lia |].
    rewrite <- Hreturn_is_gcd.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia |].
      rewrite <- Hreturn_is_gcd.
      apply Z.gcd_divide_r.
    + intros x Hx_mod1 Hx_mod2 Hx_pos.
      apply Z.mod_divide in Hx_mod1; [| lia].
      apply Z.mod_divide in Hx_mod2; [| lia].
      assert (Hx_dvd_gcd: (x | Zgcd a_pre b_pre)).
      {
        apply Z.gcd_greatest; assumption.
      }
      rewrite Hreturn_is_gcd in Hx_dvd_gcd.
      assert (H0_lt_a: 0 < a) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le in Hx_dvd_gcd; [| exact H0_lt_a].
      lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2_split_goal_1 : greatest_common_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  cancel.
  entailer!.
  unfold problem_13_spec.
  assert (Hb_pos: b > 0) by assumption.
  assert (Hb_dvd_a: (b | a)).
  {
    assert (Hrem_is_mod: Z.rem a b = a mod b) by (apply Z.rem_mod_nonneg; lia).
    rewrite Hrem_is_mod in PreH1.
    apply Z.mod_divide; lia.
  }
  assert (Hgcd_eq: Zgcd a b = b).
  {
    apply Z.le_antisymm.
    - assert (H0_lt_b: 0 < b) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le; [exact H0_lt_b |].
      apply Z.gcd_divide_r.
    - assert (H0_lt_gcd: 0 < Zgcd a b).
      {
        assert (Hgcd_ge: 0 <= Zgcd a b) by apply Z.gcd_nonneg.
        apply Z.le_lteq in Hgcd_ge.
        destruct Hgcd_ge as [Hlt | Heq].
        - exact Hlt.
        - exfalso.
          symmetry in Heq.
          apply Z.gcd_eq_0_r in Heq.
          lia.
      }
      apply Z.divide_pos_le; [exact H0_lt_gcd |].
      apply Z.gcd_greatest; [assumption | apply Z.divide_refl].
  }
  assert (Hreturn_is_gcd: Zgcd a_pre b_pre = b) by lia.
  split.
  - apply Z.mod_divide; [lia |].
    rewrite <- Hreturn_is_gcd.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia |].
      rewrite <- Hreturn_is_gcd.
      apply Z.gcd_divide_r.
    + intros x Hx_mod1 Hx_mod2 Hx_pos.
      apply Z.mod_divide in Hx_mod1; [| lia].
      apply Z.mod_divide in Hx_mod2; [| lia].
      assert (Hx_dvd_gcd: (x | Zgcd a_pre b_pre)).
      {
        apply Z.gcd_greatest; assumption.
      }
      rewrite Hreturn_is_gcd in Hx_dvd_gcd.
      assert (H0_lt_b: 0 < b) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le in Hx_dvd_gcd; [| exact H0_lt_b].
      lia.
Qed.

Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  right.
  pre_process.
  cancel.
  entailer!.
  unfold problem_13_spec.
  assert (Hb_pos: b > 0) by assumption.
  assert (Hb_dvd_a: (b | a)).
  {
    assert (Hrem_is_mod: Z.rem a b = a mod b) by (apply Z.rem_mod_nonneg; lia).
    rewrite Hrem_is_mod in PreH1.
    apply Z.mod_divide; lia.
  }
  assert (Hgcd_eq: Zgcd a b = b).
  {
    apply Z.le_antisymm.
    - assert (H0_lt_b: 0 < b) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le; [exact H0_lt_b |].
      apply Z.gcd_divide_r.
    - assert (H0_lt_gcd: 0 < Zgcd a b).
      {
        assert (Hgcd_ge: 0 <= Zgcd a b) by apply Z.gcd_nonneg.
        apply Z.le_lteq in Hgcd_ge.
        destruct Hgcd_ge as [Hlt | Heq].
        - exact Hlt.
        - exfalso.
          symmetry in Heq.
          apply Z.gcd_eq_0_r in Heq.
          lia.
      }
      apply Z.divide_pos_le; [exact H0_lt_gcd |].
      apply Z.gcd_greatest; [assumption | apply Z.divide_refl].
  }
  assert (Hreturn_is_gcd: Zgcd a_pre b_pre = b) by lia.
  split.
  - apply Z.mod_divide; [lia |].
    rewrite <- Hreturn_is_gcd.
    apply Z.gcd_divide_l.
  - split.
    + apply Z.mod_divide; [lia |].
      rewrite <- Hreturn_is_gcd.
      apply Z.gcd_divide_r.
    + intros x Hx_mod1 Hx_mod2 Hx_pos.
      apply Z.mod_divide in Hx_mod1; [| lia].
      apply Z.mod_divide in Hx_mod2; [| lia].
      assert (Hx_dvd_gcd: (x | Zgcd a_pre b_pre)).
      {
        apply Z.gcd_greatest; assumption.
      }
      rewrite Hreturn_is_gcd in Hx_dvd_gcd.
      assert (H0_lt_b: 0 < b) by (apply Z.gt_lt; assumption).
      apply Z.divide_pos_le in Hx_dvd_gcd; [| exact H0_lt_b].
      lia.
Qed. 

