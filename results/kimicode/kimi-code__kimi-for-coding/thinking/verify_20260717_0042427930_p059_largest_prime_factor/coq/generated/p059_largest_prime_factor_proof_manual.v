Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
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
From SimpleC.EE.CAV.verify_20260717_0042427930_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma proof_of_largest_prime_factor_safety_wit_1 : largest_prime_factor_safety_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_2 : largest_prime_factor_safety_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_3 : largest_prime_factor_safety_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_4 : largest_prime_factor_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_safety_wit_7 : largest_prime_factor_safety_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold lpf_inv; repeat split; try lia;
      try (apply Z.mod_same; lia); try (exfalso; lia); try auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    match goal with H : lpf_inv _ _ _ |- _ => unfold lpf_inv in H; destruct H as [Hn [Hmod [Hp1 [Hp2 Hq]]]] end.
    assert (Hii : i * i <= n).
    { assert (Hqr : n = i * (Z.quot n i) + Z.rem n i) by (apply Z.quot_rem; lia).
      assert (Hrem : 0 <= Z.rem n i < i).
      { split.
        - apply Z.rem_nonneg; lia.
        - assert (Z.abs (Z.rem n i) < Z.abs i) by (apply Z.rem_bound_abs; lia).
          rewrite Z.abs_eq in * by (try apply Z.rem_nonneg; lia).
          rewrite Z.abs_eq in * by lia.
          lia. }
      nia. }
    unfold lpf_while_inv. repeat split.
    + dump_pre_spatial; nia.
    + dump_pre_spatial; nia.
    + dump_pre_spatial; nia.
    + dump_pre_spatial; nia.
    + intros p Hpp Hle Hlt Hdiv. destruct (Hp1 p Hpp Hle Hlt Hdiv); auto.
      dump_pre_spatial; nia.
    + intros p Hpp Hle Hlt Hndiv. apply Hp2; auto.
      dump_pre_spatial; nia.
    + intros q0 Hqq Hge Hdiv. apply Hq; auto. lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    match goal with H : lpf_while_inv _ _ _ |- _ => unfold lpf_while_inv in H; destruct H as [_ [_ [Hle_n [Hmod [Hp1 [Hp2 Hq]]]]]] end.
    unfold lpf_inv. repeat split.
    + lia.
    + lia.
    + intros p Hpp Hle Hlt Hdiv. destruct (Hp1 p Hpp Hle Hlt Hdiv); auto.
    + intros p Hpp Hle Hlt Hndiv.
      assert (p < i + 1) by lia.
      destruct (Z_lt_ge_dec p i) as [Hpi | Hpi].
      * apply Hp2; auto.
      * assert (p = i) by lia. subst p.
        assert (~ (i | n)) by (rewrite <- Z.rem_divide; lia).
        contradiction.
    + intros q0 Hqq Hge Hdiv.
      assert (q0 > i) by lia.
      apply Hq; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    match goal with H : lpf_while_inv _ _ _ |- _ => unfold lpf_while_inv in H; destruct H as [_ [_ [Hle_n [Hmod [Hp1 [Hp2 Hq]]]]]] end.
    assert (Heq : n = i) by lia.
    unfold lpf_inv. repeat split.
    + lia.
    + lia.
    + intros p Hpp Hle Hlt Hdiv. destruct (Hp1 p Hpp Hle Hlt Hdiv); auto.
      subst n. exfalso. lia.
    + intros p Hpp Hle Hlt Hndiv.
      assert (p < i + 1) by lia.
      destruct (Z_lt_ge_dec p i) as [Hpi | Hpi].
      * apply Hp2; auto.
      * assert (p = i) by lia. subst p. subst n. auto.
    + intros q0 Hqq Hge Hdiv.
      assert (q0 > i) by lia.
      apply Hq; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    match goal with H : lpf_while_inv _ _ _ |- _ => unfold lpf_while_inv in H; destruct H as [_ [_ [Hle_n [Hmod [Hp1 [Hp2 Hq]]]]]] end.
    assert (Hdivi : (i | n)) by (rewrite Z.rem_divide; lia).
    assert (Hn_eq : n = i * (Z.quot n i)).
    { assert (Hqr : n = i * (Z.quot n i) + Z.rem n i) by (apply Z.quot_rem; lia).
      assert (Z.rem n i = 0) by (rewrite Z.rem_divide; lia).
      nia. }
    assert (Hge : Z.quot n i >= i).
    { assert (Hpos : Z.quot n i >= 1) by nia.
      destruct (Z_lt_ge_dec (Z.quot n i) i) as [Hlt | Hge'].
      - assert (Hne : Z.quot n i <> 1).
        { intros Heq1. rewrite Heq1 in Hn_eq. assert (n = i) by nia. lia. }
        assert (Hlt2 : 1 < Z.quot n i < i) by lia.
        destruct (prime_divisor_exists (Z.quot n i) Hlt2) as [p [Hpp Hdivp]].
        assert (Hpn : (p | n)) by (rewrite Hn_eq; apply Z.divide_mul_r; auto).
        assert (Hpi : p < i) by (apply Zdivide_le in Hdivp; auto with zarith; lia).
        destruct (Hp1 p Hpp) as [Hf | Heq]; try (auto with zarith; lia).
        + contradiction.
        + assert (n > p) by nia. nia.
      - lia. }
    assert (Hii : i * i <= n) by nia.
    unfold lpf_while_inv. repeat split.
    + assert (i <= INT_MAX - 1) by nia. lia.
    + assert (Z.quot n i >= 2) by nia. lia.
    + nia.
    + apply Zdivide_mod. apply Z.divide_trans with n; auto.
      apply Zmod_divide; lia.
    + intros p Hpp Hle_p Hlt_p Hdiv.
      assert (~ (p | n)).
      { intros Hpn. destruct (Hp1 p Hpp Hle_p Hlt_p Hpn) as [Hf | Heq].
        - contradiction.
        - assert (n > i) by lia. assert (p < i) by lia. nia. }
      contradiction.
    + intros p Hpp Hle_p Hlt_p Hndiv.
      assert (p < i) by lia. nia.
    + intros q0 Hqq Hgt Hdiv.
      assert (Hqn : (q0 | n)) by (apply Hq; auto).
      assert (~ (q0 | i)).
      { intros Hdiv_i. assert (q0 <= i) by (apply Zdivide_le; auto with zarith; lia). lia. }
      destruct (prime_mult q0 Hqq _ _ Hqn) as [Hbad | Hgood]; auto.
      contradiction.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    match goal with H : lpf_inv _ _ _ |- _ => unfold lpf_inv in H; destruct H as [Hn [Hmod [Hp1 [Hp2 Hq]]]] end.
    unfold problem_59_spec.
    assert (Hii : i * i > n).
    { assert (Hqr : n = i * (Z.quot n i) + Z.rem n i) by (apply Z.quot_rem; lia).
      assert (Hrem : 0 <= Z.rem n i < i).
      { split.
        - apply Z.rem_nonneg; lia.
        - assert (Z.abs (Z.rem n i) < Z.abs i) by (apply Z.rem_bound_abs; lia).
          rewrite Z.abs_eq in * by (try apply Z.rem_nonneg; lia).
          rewrite Z.abs_eq in * by lia.
          lia. }
      nia. }
    repeat split.
    + apply prime_alt. split; [lia |].
      intros d [Hd1 Hd2] Hdiv.
      destruct Hdiv as [k Hk].
      assert (Hk1 : k >= 2) by nia.
      destruct (Z_le_gt_dec d k) as [Hdk | Hdk].
      * assert (Hdm : 1 < d < n) by nia.
        destruct (prime_divisor_exists d Hdm) as [p [Hpp Hdivp]].
        assert (Hpn : (p | n)) by (rewrite Hk; apply Z.divide_mul_r; auto).
        assert (Hpi : p < i) by (assert (p * p <= n) by nia; nia).
        destruct (Hp1 p Hpp) as [Hf | Heq]; try (auto with zarith; lia).
        -- contradiction.
        -- nia.
      * assert (Hkm : 1 < k < n) by nia.
        destruct (prime_divisor_exists k Hkm) as [p [Hpp Hdivp]].
        assert (Hpn : (p | n)) by (rewrite Hk; apply Z.divide_mul_l; auto).
        assert (Hpi : p < i) by (assert (p * p <= n) by nia; nia).
        destruct (Hp1 p Hpp) as [Hf | Heq]; try (auto with zarith; lia).
        -- contradiction.
        -- nia.
    + apply Zmod_divide; lia.
    + intros q0 Hqq Hdiv.
      destruct (Z_lt_ge_dec q0 i) as [Hqi | Hqi].
      * destruct (Hp1 q0 Hqq) as [Hf | Heq]; try (auto with zarith; lia).
        -- apply Hp2; auto.
        -- lia.
      * assert (Hqn : (q0 | n)) by (apply Hq; auto).
        apply Zdivide_le; auto with zarith.
Qed.
