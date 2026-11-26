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
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.CAV.verify_20260708_15192131225_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260708_15192131225_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p024_largest_divisor.
Local Open Scope sac.

Lemma bound_i_from_sq :
  forall i : Z, 2 <= i -> (i - 1) * (i - 1) <= 46340 * 46340 -> i <= 46341.
Proof.
  intros i Hi Hsq.
  destruct (Z_lt_le_dec 46340 (i - 1)) as [Hgt | Hle].
  - assert (Hcontra : 46340 * 46340 < (i - 1) * (i - 1)).
    { apply Zmult_lt_compat; lia. }
    lia.
  - lia.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof.
  unfold largest_divisor_safety_wit_2_split_goal_1.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  entailer!.
  assert (H46340sq : 46340 * 46340 = 2147395600) by reflexivity.
  assert (Hsq : (i - 1) * (i - 1) <= 46340 * 46340) by lia.
  pose proof (bound_i_from_sq i PreH1 Hsq) as Hi_bound.
  destruct (Z_le_dec i 46340) as [Hi_le_46340 | Hi_gt_46340].
  - assert (i * i <= 46340 * 46340) by (apply Zmult_le_compat; lia).
    lia.
  - assert (Hi_eq_46341 : i = 46341) by lia.
    subst i.
    assert (Hn_eq : n_pre = 46340 * 46340) by lia.
    pose proof (PreH3 46340) as Hmod.
    assert (Hk : (2 <= 46340 /\ 46340 < 46341)) by lia.
    apply Hmod in Hk.
    rewrite Hn_eq in Hk.
    compute in Hk.
    lia.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof.
  unfold largest_divisor_safety_wit_2_split_goal_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  unfold largest_divisor_safety_wit_2.
  left.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6.
  entailer!.
  assert (H46340sq : 46340 * 46340 = 2147395600) by reflexivity.
  assert (Hsq : (i - 1) * (i - 1) <= 46340 * 46340) by lia.
  pose proof (bound_i_from_sq i PreH1 Hsq) as Hi_bound.
  destruct (Z_le_dec i 46340) as [Hi_le_46340 | Hi_gt_46340].
  - assert (i * i <= 46340 * 46340) by (apply Zmult_le_compat; lia).
    lia.
  - assert (Hi_eq_46341 : i = 46341) by lia.
    subst i.
    assert (Hn_eq : n_pre = 46340 * 46340) by lia.
    pose proof (PreH3 46340) as Hmod.
    assert (Hk : (2 <= 46340 /\ 46340 < 46341)) by lia.
    apply Hmod in Hk.
    rewrite Hn_eq in Hk.
    compute in Hk.
    lia.
Qed.

Lemma proof_of_largest_divisor_safety_wit_7_split_goal_1 : largest_divisor_safety_wit_7_split_goal_1.
Proof.
  unfold largest_divisor_safety_wit_7_split_goal_1.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
Qed.

Lemma proof_of_largest_divisor_safety_wit_7_split_goal_2 : largest_divisor_safety_wit_7_split_goal_2.
Proof.
  unfold largest_divisor_safety_wit_7_split_goal_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_largest_divisor_safety_wit_7 : largest_divisor_safety_wit_7.
Proof.
  unfold largest_divisor_safety_wit_7.
  left.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  unfold largest_divisor_entail_wit_2_split_goal_1.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
  1: {
    destruct (Z.eq_dec i 2) as [Hi2 | Hi_not2].
    - subst i. exact PreH1.
    - assert (H2_lt_i : 2 < i) by lia.
      pose proof (PreH5 2) as H2.
      assert (Hrange : (2 <= 2) /\ (2 < i)) by lia.
      apply H2 in Hrange.
      exact Hrange.
  }
  replace ((i + 1) - 1) with i by lia.
  exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof.
  unfold largest_divisor_entail_wit_2_split_goal_2.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  unfold largest_divisor_entail_wit_2.
  right.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
  entailer!.
  1: {
    destruct (Z.eq_dec i 2) as [Hi2 | Hi_not2].
    - subst i. exact PreH1.
    - assert (H2_lt_i : 2 < i) by lia.
      pose proof (PreH5 2) as H2.
      assert (Hrange : (2 <= 2) /\ (2 < i)) by lia.
      apply H2 in Hrange.
      exact Hrange.
  }
  replace ((i + 1) - 1) with i by lia.
  exact PreH1.
Qed.

Lemma no_proper_divisor_aux :
  forall n i d : Z,
    2 <= n ->
    i * i > n ->
    2 <= i ->
    (forall k : Z, 2 <= k /\ k < i -> n mod k <> 0) ->
    2 <= d ->
    d < n ->
    n mod d <> 0.
Proof.
  intros n i d Hn Hi_sq Hi Hno_div Hd Hd_lt_n.
  destruct (Z_lt_le_dec d i) as [Hd_lt_i | Hi_le_d].
  - apply Hno_div. lia.
  - (* d >= i. Prove n mod d <> 0 by contradiction *)
    intro Hmod0.
    assert (Hd_nonzero : d <> 0) by lia.
    assert (Hdiv_eq : n = d * (n / d) + n mod d).
    { apply (Z.div_mod n d Hd_nonzero). }
    rewrite Hmod0 in Hdiv_eq.
    assert (Hn_eq : (n / d) * d = n) by lia.
    assert (Hq_lt_i : n / d < i).
    {
      assert (Hd_sq_gt_n : d * d > n).
      { assert (d * d >= i * i) by nia. lia. }
      assert (Hq_lt_d : n / d < d).
      { apply Z.div_lt_upper_bound; lia. }
      destruct (Z_lt_le_dec (n / d) i) as [Hlt | Hge].
      + exact Hlt.
      + assert (Hn_ge : (n / d) * d >= i * i).
        { nia. }
        lia.
    }
    assert (Hq_ge_2 : 2 <= n / d).
    {
      destruct (Z_lt_le_dec (n / d) 2) as [Hlt2 | Hge2].
      - assert (n / d = 1) by lia.
        rewrite H in Hn_eq.
        assert (d = n) by lia.
        lia.
      - exact Hge2.
    }
    apply Hno_div with (k := n / d).
    split; [exact Hq_ge_2 | exact Hq_lt_i].
    apply Z.mod_divide; [lia | exists d; lia].
Qed.

Lemma largest_divisor_bound :
  forall n i d : Z,
    2 <= n ->
    2 <= i ->
    i * i <= n ->
    n mod i = 0 ->
    (forall k : Z, 2 <= k /\ k < i -> n mod k <> 0) ->
    2 <= d ->
    d < n ->
    n mod d = 0 ->
    d <= n / i.
Proof.
  intros n i d Hn Hi Hi_sq Hmod_i Hno_div Hd Hd_lt_n Hmod_d.
  destruct (Z_le_gt_dec d (n / i)) as [Hle | Hgt].
  - exact Hle.
  - assert (Hcomp_lt_i : n / d < i).
    {
      assert (Hd_pos : 0 < d) by lia.
      assert (Hi_pos : 0 < i) by lia.
      assert (Hd_mul_i_gt_n : d * i > n).
      {
        assert (d * i > n / i * i) by nia.
        assert (n / i * i <= n).
        { rewrite Z.mul_comm. apply Z.mul_div_le; lia. }
        lia.
      }
      assert (Hdiv_eq : (n / d) * d = n).
      {
        assert (Hd_pos' : d <> 0) by lia.
        pose proof (Z.div_mod n d Hd_pos') as Hdm.
        rewrite Hmod_d in Hdm.
        rewrite Z.mul_comm.
        symmetry.
        exact Hdm.
      }
      assert (H_lt : (n / d) * d < i * d) by lia.
      apply Zmult_lt_reg_r with (p := d) in H_lt; [| lia].
      exact H_lt.
    }
    assert (Hcomp_ge_2 : 2 <= n / d).
    {
      destruct (Z_lt_le_dec (n / d) 2) as [Hlt2 | Hge2].
      - assert (n / d = 1) by lia.
        rewrite H in Hmod_d.
        assert (d = n) by lia.
        lia.
      - exact Hge2.
    }
    apply Hno_div with (k := n / d).
    split; [exact Hcomp_ge_2 | exact Hcomp_lt_i].
    apply Z.mod_divide; lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  unfold largest_divisor_return_wit_1_split_goal_1.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre.
  assert (Hn_pre_pos : 0 <= n_pre) by lia.
  rewrite !Z2Nat.id by lia.
  split; [| split].
  - apply Nat.mod_1_l.
    apply Nat2Z.inj_lt.
    rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
    lia.
  - apply Nat2Z.inj_lt.
    rewrite !Z2Nat.id by lia.
    lia.
  - intros j Hj Hmod.
    destruct Hj as [Hj_pos Hj_lt].
    destruct (Nat.lt_trichotomy j 2) as [Hj_lt_2 | [Hj_eq_1 | Hj_gt_2]].
    + assert (j = 1)%nat by lia. subst. lia.
    + subst. lia.
    + assert (Hd_ge_2 : 2 <= Z.of_nat j) by lia.
      assert (Hd_lt_n : Z.of_nat j < n_pre).
      { apply Nat2Z.inj_lt. exact Hj_lt. }
      assert (Hmod_z : n_pre mod (Z.of_nat j) = 0).
      {
        apply Nat2Z.inj with (f := Z.of_nat) in Hmod.
        rewrite Nat2Z.inj_mod, !Z2Nat.id in Hmod by lia.
        exact Hmod.
      }
      eapply no_proper_divisor_aux with (i := i) (d := Z.of_nat j); eauto.
      lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  unfold largest_divisor_return_wit_1.
  left.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre.
  assert (Hn_pre_pos : 0 <= n_pre) by lia.
  rewrite !Z2Nat.id by lia.
  split; [| split].
  - apply Nat.mod_1_l.
    apply Nat2Z.inj_lt.
    rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
    lia.
  - apply Nat2Z.inj_lt.
    rewrite !Z2Nat.id by lia.
    lia.
  - intros j Hj Hmod.
    destruct Hj as [Hj_pos Hj_lt].
    destruct (Nat.lt_trichotomy j 2) as [Hj_lt_2 | [Hj_eq_1 | Hj_gt_2]].
    + assert (j = 1)%nat by lia. subst. lia.
    + subst. lia.
    + assert (Hd_ge_2 : 2 <= Z.of_nat j) by lia.
      assert (Hd_lt_n : Z.of_nat j < n_pre).
      { apply Nat2Z.inj_lt. exact Hj_lt. }
      assert (Hmod_z : n_pre mod (Z.of_nat j) = 0).
      {
        apply Nat2Z.inj with (f := Z.of_nat) in Hmod.
        rewrite Nat2Z.inj_mod, !Z2Nat.id in Hmod by lia.
        exact Hmod.
      }
      eapply no_proper_divisor_aux with (i := i) (d := Z.of_nat j); eauto.
      lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  unfold largest_divisor_return_wit_2_split_goal_1.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre.
  assert (Hn_pre_pos : 0 <= n_pre) by lia.
  assert (Hi_pos : 0 < i) by lia.
  rewrite !Z2Nat.id by lia.
  rewrite Z2Nat.inj_div by lia.
  split; [| split].
  - apply Nat.mod_divide.
    * apply Nat2Z.inj_lt.
      rewrite !Z2Nat.id by lia.
      apply Z.div_pos; lia.
    * exists (Z.to_nat i).
      rewrite Nat2Z.inj_mul.
      rewrite !Z2Nat.id by lia.
      apply Z.mul_div_eq; lia.
  - apply Nat2Z.inj_lt.
    rewrite !Z2Nat.id by lia.
    apply Z.div_lt_upper_bound; lia.
  - intros j Hj Hmod.
    destruct Hj as [Hj_pos Hj_lt].
    destruct (Nat.lt_trichotomy j 2) as [Hj_lt_2 | [Hj_eq_1 | Hj_gt_2]].
    + assert (j = 1)%nat by lia. subst.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assert (1 <= n_pre / i).
      { apply Z.div_le_lower_bound; lia. }
      lia.
    + subst.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assert (1 <= n_pre / i).
      { apply Z.div_le_lower_bound; lia. }
      lia.
    + assert (Hd_ge_2 : 2 <= Z.of_nat j) by lia.
      assert (Hd_lt_n : Z.of_nat j < n_pre).
      { apply Nat2Z.inj_lt. exact Hj_lt. }
      assert (Hmod_z : n_pre mod (Z.of_nat j) = 0).
      {
        apply Nat2Z.inj with (f := Z.of_nat) in Hmod.
        rewrite Nat2Z.inj_mod, !Z2Nat.id in Hmod by lia.
        exact Hmod.
      }
      eapply largest_divisor_bound with (i := i) (d := Z.of_nat j); eauto.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assumption.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  unfold largest_divisor_return_wit_2.
  left.
  intros n_pre i PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre.
  assert (Hn_pre_pos : 0 <= n_pre) by lia.
  assert (Hi_pos : 0 < i) by lia.
  rewrite !Z2Nat.id by lia.
  rewrite Z2Nat.inj_div by lia.
  split; [| split].
  - apply Nat.mod_divide.
    * apply Nat2Z.inj_lt.
      rewrite !Z2Nat.id by lia.
      apply Z.div_pos; lia.
    * exists (Z.to_nat i).
      rewrite Nat2Z.inj_mul.
      rewrite !Z2Nat.id by lia.
      apply Z.mul_div_eq; lia.
  - apply Nat2Z.inj_lt.
    rewrite !Z2Nat.id by lia.
    apply Z.div_lt_upper_bound; lia.
  - intros j Hj Hmod.
    destruct Hj as [Hj_pos Hj_lt].
    destruct (Nat.lt_trichotomy j 2) as [Hj_lt_2 | [Hj_eq_1 | Hj_gt_2]].
    + assert (j = 1)%nat by lia. subst.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assert (1 <= n_pre / i).
      { apply Z.div_le_lower_bound; lia. }
      lia.
    + subst.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assert (1 <= n_pre / i).
      { apply Z.div_le_lower_bound; lia. }
      lia.
    + assert (Hd_ge_2 : 2 <= Z.of_nat j) by lia.
      assert (Hd_lt_n : Z.of_nat j < n_pre).
      { apply Nat2Z.inj_lt. exact Hj_lt. }
      assert (Hmod_z : n_pre mod (Z.of_nat j) = 0).
      {
        apply Nat2Z.inj with (f := Z.of_nat) in Hmod.
        rewrite Nat2Z.inj_mod, !Z2Nat.id in Hmod by lia.
        exact Hmod.
      }
      eapply largest_divisor_bound with (i := i) (d := Z.of_nat j); eauto.
      apply Nat2Z.inj_le.
      rewrite !Z2Nat.id by lia.
      assumption.
Qed.
