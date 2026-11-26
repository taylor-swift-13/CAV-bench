Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260613_06493123856_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i * i <= n_pre).
    {
      assert (0 <= i) by lia.
      assert (i * i <= i * (n_pre ÷ i)).
      {
        apply Z.mul_le_mono_nonneg_l.
        - lia.
        - exact H0.
      }
      assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
      lia.
    }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i * i <= n_pre).
    {
      assert (0 <= i) by lia.
      assert (i * i <= i * (n_pre ÷ i)).
      {
        apply Z.mul_le_mono_nonneg_l.
        - lia.
        - exact H0.
      }
      assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
      lia.
    }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i * i <= n_pre).
    {
      assert (0 <= i) by lia.
      assert (i * i <= i * (n_pre ÷ i)).
      {
        apply Z.mul_le_mono_nonneg_l.
        - lia.
        - exact H0.
      }
      assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
      lia.
    }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (i * i <= n_pre).
    {
      assert (0 <= i) by lia.
      assert (i * i <= i * (n_pre ÷ i)).
      {
        apply Z.mul_le_mono_nonneg_l.
        - lia.
        - exact H0.
      }
      assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
      lia.
    }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  Exists i.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (
        assert (i * i <= n_pre) by (
          pose proof H0 as Hi_div;
          assert (0 <= i) by lia;
          assert (i * i <= i * (n_pre ÷ i)) by (
            apply Z.mul_le_mono_nonneg_l;
            [lia | exact H0]
          );
          assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia);
          lia
        );
        nia
      ).
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  Exists d_3.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (
        assert (i * i <= n_pre) by (
          pose proof H0 as Hi_div;
          assert (0 <= i) by lia;
          assert (i * i <= i * (n_pre ÷ i)) by (
            apply Z.mul_le_mono_nonneg_l;
            [lia | exact H0]
          );
          assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia);
          lia
        );
        nia
      ).
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  pre_process.
  Right.
  Exists d_3.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try reflexivity;
      try (
        assert (i * i <= n_pre) by (
          pose proof H0 as Hi_div;
          assert (0 <= i) by lia;
          assert (i * i <= i * (n_pre ÷ i)) by (
            apply Z.mul_le_mono_nonneg_l;
            [lia | exact H0]
          );
          assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia);
          lia
        );
        nia
      ).
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (i * i <= n_pre).
      {
        pose proof H0 as Hi_div.
        assert (0 <= i) by lia.
        assert (i * i <= i * (n_pre ÷ i)) by (
          apply Z.mul_le_mono_nonneg_l;
          [lia | exact H0]
        ).
        assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
        lia.
      }
      nia.
    + dump_pre_spatial.
      assert (i * i <= n_pre).
      {
        pose proof H0 as Hi_div.
        assert (0 <= i) by lia.
        assert (i * i <= i * (n_pre ÷ i)) by (
          apply Z.mul_le_mono_nonneg_l;
          [lia | exact H0]
        ).
        assert (i * (n_pre ÷ i) <= n_pre) by (apply Z.mul_quot_le; lia).
        lia.
      }
      nia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      intros d Hd.
      assert (d < i \/ d = i) by lia.
      destruct H11 as [Hlt | Heq].
      * apply H10. lia.
      * subst d. exact H.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_150_spec.
      split.
      * intros Hp.
        assert (Hddiv : (d | n_pre)).
        { apply (proj1 (Z.rem_divide n_pre d ltac:(lia))). exact H11. }
        pose proof (prime_divisors _ Hp d Hddiv) as Hcases.
        destruct Hcases as [Hd | [Hd | [Hd | Hd]]]; lia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_150_spec.
      split.
      * intros _. reflexivity.
      * intros Hnprime.
        pose proof (not_prime_divide n_pre ltac:(lia) Hnprime) as [a [[Ha_gt1 Ha_lt] Ha_div]].
        assert (Ha_pos : 0 < a) by lia.
        assert (Ha_rem : Z.rem n_pre a = 0).
        { apply (proj2 (Z.rem_divide n_pre a ltac:(lia))). exact Ha_div. }
        destruct (Z_lt_ge_dec a i) as [Ha_small | Ha_big].
        { pose proof (H9 a) as Hnodiv.
          specialize (Hnodiv ltac:(lia)).
          lia.
        }
        assert (Hq_eq : n_pre = a * (n_pre ÷ a)).
        { apply (proj2 (Z.quot_exact n_pre a ltac:(lia))). exact Ha_rem. }
        assert (Hq_pos : 0 < n_pre ÷ a).
        {
          destruct (Z_le_gt_dec (n_pre ÷ a) 0) as [Hq_nonpos | Hq_pos].
          - rewrite Hq_eq in H. nia.
          - lia.
        }
        assert (Hq_ge_2 : 2 <= n_pre ÷ a).
        {
          assert (1 < n_pre ÷ a).
          {
            destruct (Z_le_gt_dec (n_pre ÷ a) 1) as [Hle | Hgt].
            - rewrite Hq_eq in Ha_lt. nia.
            - lia.
          }
          lia.
        }
        assert (Hq_lt_i : n_pre ÷ a < i).
        {
          assert (n_pre ÷ a <= n_pre ÷ i).
          { apply Z.quot_le_compat_l; lia. }
          lia.
        }
        assert (Hq_div : ((n_pre ÷ a) | n_pre)).
        {
          exists a.
          replace (n_pre ÷ a * a) with (a * (n_pre ÷ a)) by ring.
          exact Hq_eq.
        }
        assert (Hq_rem : Z.rem n_pre (n_pre ÷ a) = 0).
        { apply (proj2 (Z.rem_divide n_pre (n_pre ÷ a) ltac:(lia))). exact Hq_div. }
        pose proof (H9 (n_pre ÷ a)) as Hnodiv.
        specialize (Hnodiv ltac:(lia)).
        lia.
Qed.
