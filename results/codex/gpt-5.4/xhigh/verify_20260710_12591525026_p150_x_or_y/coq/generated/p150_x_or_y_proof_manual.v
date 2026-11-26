Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260710_12591525026_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y Coq.ZArith.Znumtheory.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  unfold p150_x_or_y_safety_wit_9.
  intros.
  entailer!.
  rewrite Z.quot_div_nonneg in H0 by lia.
  assert (Hi_lt_n : i < n_pre).
  {
    destruct (Z_lt_ge_dec i n_pre) as [Hlt | Hge]; auto.
    assert (i = n_pre \/ i > n_pre) by lia.
    destruct H15 as [Heq | Hgt].
    - subst i.
      assert (Hdivsame : n_pre / n_pre = 1) by (apply Z.div_same; lia).
      rewrite Hdivsame in H0.
      lia.
    - assert (Hdivsmall : n_pre / i = 0) by (apply Z.div_small; lia).
      rewrite Hdivsmall in H0.
      lia.
  }
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  unfold p150_x_or_y_safety_wit_10.
  intros.
  entailer!.
  rewrite Z.quot_div_nonneg in H0 by lia.
  assert (Hi_lt_n : i < n_pre).
  {
    destruct (Z_lt_ge_dec i n_pre) as [Hlt | Hge]; auto.
    assert (i = n_pre \/ i > n_pre) by lia.
    destruct H15 as [Heq | Hgt].
    - subst i.
      assert (Hdivsame : n_pre / n_pre = 1) by (apply Z.div_same; lia).
      rewrite Hdivsame in H0.
      lia.
    - assert (Hdivsmall : n_pre / i = 0) by (apply Z.div_small; lia).
      rewrite Hdivsmall in H0.
      lia.
  }
  lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  unfold p150_x_or_y_entail_wit_1.
  intros.
  entailer!.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2 : p150_x_or_y_entail_wit_2.
Proof.
  unfold p150_x_or_y_entail_wit_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_1 : p150_x_or_y_entail_wit_3_1.
Proof.
  unfold p150_x_or_y_entail_wit_3_1.
  intros.
  entailer!.
  - intros _.
    exists i.
    split.
    + split.
      * lia.
      * rewrite Z.quot_div_nonneg in H0 by lia.
        assert (Hsq : i * i <= n_pre).
        {
          apply Znot_gt_le.
          intro Hgt.
          assert (Hlt : n_pre / i < i) by (apply Z.div_lt_upper_bound; lia).
          lia.
        }
        nia.
    + exact H.
  - rewrite Z.quot_div_nonneg in H0 by lia.
    assert (Hi_le_n : i <= n_pre).
    {
      destruct (Z_lt_ge_dec i n_pre) as [Hlt | Hge].
      - lia.
      - assert (i = n_pre \/ i > n_pre) by lia.
        destruct H15 as [Heq | Hgt].
        + subst i.
          assert (n_pre / n_pre = 1) by (apply Z.div_same; lia).
          lia.
        + assert (n_pre / i = 0) by (apply Z.div_small; lia).
          lia.
    }
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_2 : p150_x_or_y_entail_wit_3_2.
Proof.
  unfold p150_x_or_y_entail_wit_3_2.
  intros.
  entailer!.
  - intros Hisp0.
    destruct (H8 Hisp0) as [d [[[Hd2 Hdlt] Hdn] Hmod]].
    exists d.
    split.
    + split; lia.
    + exact Hmod.
  - intros Hisp1 d [Hd2 Hdlt].
    assert (d < i \/ d = i) by lia.
    destruct H15 as [Hdlt' | ->].
    + apply H7; lia.
    + exact H.
  - rewrite Z.quot_div_nonneg in H0 by lia.
    assert (Hi_le_n : i <= n_pre).
    {
      destruct (Z_lt_ge_dec i n_pre) as [Hlt | Hge].
      - lia.
      - assert (i = n_pre \/ i > n_pre) by lia.
        destruct H15 as [Heq | Hgt].
        + subst i.
          assert (n_pre / n_pre = 1) by (apply Z.div_same; lia).
          lia.
        + assert (n_pre / i = 0) by (apply Z.div_small; lia).
          lia.
    }
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_4 : p150_x_or_y_entail_wit_4.
Proof.
  unfold p150_x_or_y_entail_wit_4.
  intros.
  entailer!.
  rewrite Z.quot_div_nonneg in H2 by lia.
  assert (Hisp1 : isp = 1) by lia.
  assert (Hn_gt1 : 1 < n_pre) by lia.
  destruct (prime_dec n_pre) as [Hp | Hnp].
  - exact Hp.
  - exfalso.
    destruct (not_prime_divide n_pre Hn_gt1 Hnp) as [d [[Hdgt1 Hdlt_n] Hdiv]].
    destruct (Z_lt_ge_dec d i) as [Hdlt_i | Hdge_i].
    + pose proof (H5 Hisp1 d) as Hnodiv.
      pose proof (proj2 (Z.rem_divide n_pre d ltac:(lia)) Hdiv) as Hmod.
      apply (Hnodiv ltac:(lia)).
      exact Hmod.
    + set (q := n_pre / d).
      assert (Heq : n_pre = d * q).
      {
        subst q.
        apply Zdivide_Zdiv_eq.
        - lia.
        - exact Hdiv.
      }
      assert (Hqpos : 0 < q < n_pre).
      {
        subst q.
        apply Zdivide_Zdiv_lt_pos.
        - lia.
        - lia.
        - exact Hdiv.
      }
      assert (Hq2 : 2 <= q).
      {
        assert (1 <= q) by lia.
        destruct (Z.eq_dec q 1) as [-> | Hqne1].
        - lia.
        - lia.
      }
      assert (Hqle : q <= n_pre / i).
      {
        subst q.
        apply Z.div_le_compat_l; lia.
      }
      assert (Hqlt : q < i) by lia.
      assert (Hqdiv : (q | n_pre)).
      {
        exists d.
        exact Heq.
      }
      pose proof (H5 Hisp1 q) as Hnodiv_q.
      pose proof (proj2 (Z.rem_divide n_pre q ltac:(lia)) Hqdiv) as Hmod_q.
      apply (Hnodiv_q ltac:(lia)).
      exact Hmod_q.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_5 : p150_x_or_y_entail_wit_5.
Proof.
  unfold p150_x_or_y_entail_wit_5.
  intros.
  entailer!.
  destruct (H6 H7) as [d [[[Hd2 Hdlt] Hdn] Hmod]].
  Exists d.
  entailer!.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  unfold p150_x_or_y_return_wit_1.
  intros.
  entailer!.
  unfold problem_150_spec.
  split.
  - intro Hprime.
    exfalso.
    assert (Hdiv : (d | n_pre)).
    {
      apply (proj1 (Z.rem_divide n_pre d ltac:(lia))).
      assumption.
    }
    pose proof (prime_divisors n_pre Hprime d Hdiv) as Hcases.
    destruct Hcases as [Hcase | [Hcase | [Hcase | Hcase]]]; lia.
  - intro Hnotprime.
    reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  unfold p150_x_or_y_return_wit_2.
  intros.
  entailer!.
  unfold problem_150_spec.
  split.
  - intro Hprime.
    reflexivity.
  - intro Hnot.
    contradiction.
Qed.
