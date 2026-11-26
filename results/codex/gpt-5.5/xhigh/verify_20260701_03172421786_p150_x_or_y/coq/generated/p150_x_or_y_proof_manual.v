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
From SimpleC.EE.CAV.verify_20260701_03172421786_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  pre_process.
  pose proof (Z.mul_quot_le n_pre i) as Hmul_quot.
  assert (Hn_nonneg : 0 <= n_pre) by lia.
  assert (Hi_nonzero : i <> 0) by lia.
  specialize (Hmul_quot Hn_nonneg Hi_nonzero).
  destruct Hmul_quot as [_ Hmul_quot].
  split_pures.
  - dump_pre_spatial.
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
  pose proof (Z.mul_quot_le n_pre i) as Hmul_quot.
  assert (Hn_nonneg : 0 <= n_pre) by lia.
  assert (Hi_nonzero : i <> 0) by lia.
  specialize (Hmul_quot Hn_nonneg Hi_nonzero).
  destruct Hmul_quot as [_ Hmul_quot].
  split_pures.
  - dump_pre_spatial.
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2 : p150_x_or_y_entail_wit_2.
Proof.
  pre_process.
  assert (Hn_lt_square : n_pre < i * i).
  { assert (Hn_nonneg : 0 <= n_pre) by lia.
    assert (Hi_pos : 0 < i) by lia.
    pose proof (Z.mul_succ_quot_gt n_pre i Hn_nonneg Hi_pos) as Hquot_gt.
    assert (Z.succ (n_pre ÷ i) <= i) by lia.
    nia. }
  split_pure_spatial.
  - cancel emp.
  - split_pures; try solve [dump_pre_spatial; lia].
    + dump_pre_spatial.
      intros Hisp.
      assert (Hprime : Znumtheory.prime n_pre).
      { destruct (Znumtheory.prime_dec n_pre) as [Hp | Hnotp].
        - exact Hp.
        - exfalso.
          destruct (Znumtheory.not_prime_divide n_pre ltac:(lia) Hnotp) as [d [[Hd_low Hd_high] Hd_div]].
          destruct Hd_div as [q Hn_eq].
          assert (Hq_low : 2 <= q) by nia.
          assert (Hsmall : d < i \/ q < i).
          { destruct (Z_lt_ge_dec d i) as [Hd_small | Hd_ge].
            - left; exact Hd_small.
            - right.
              destruct (Z_lt_ge_dec q i) as [Hq_small | Hq_ge].
              + exact Hq_small.
              + exfalso; nia. }
          destruct Hsmall as [Hd_small | Hq_small].
          + pose proof (H10 Hisp d ltac:(lia)) as Hd_not_rem.
            apply Hd_not_rem.
            apply (proj2 (Z.rem_divide n_pre d ltac:(lia))).
            exists q; exact Hn_eq.
          + pose proof (H10 Hisp q ltac:(lia)) as Hq_not_rem.
            apply Hq_not_rem.
            apply (proj2 (Z.rem_divide n_pre q ltac:(lia))).
            exists d; nia. }
      unfold problem_150_spec.
      split.
      * intros _; reflexivity.
      * intros Hnot_prime.
        contradiction.
    + dump_pre_spatial.
      intros Hisp.
      assert (Hnot_prime : ~ Znumtheory.prime n_pre).
      { intros Hp.
        destruct (H11 Hisp) as [d [[Hd_low Hd_high] Hd_rem]].
        pose proof (proj1 (Z.rem_divide n_pre d ltac:(lia)) Hd_rem) as Hd_div.
        pose proof (Znumtheory.prime_divisors n_pre Hp d Hd_div) as Hd_cases.
        destruct Hd_cases as [Hd_eq | [Hd_eq | [Hd_eq | Hd_eq]]]; subst; lia. }
      unfold problem_150_spec.
      split.
      * intros Hp.
        contradiction.
      * intros _.
        reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_1 : p150_x_or_y_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hi_next : i + 1 <= n_pre).
  { pose proof (Z.mul_quot_le n_pre i) as Hmul_quot.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    assert (Hi_nonzero : i <> 0) by lia.
    specialize (Hmul_quot Hn_nonneg Hi_nonzero).
    destruct Hmul_quot as [_ Hmul_quot].
    nia. }
  split_pure_spatial.
  - cancel emp.
  - split_pures; try solve [dump_pre_spatial; lia].
    + dump_pre_spatial.
      intros _.
      exists i.
      split; [lia | exact H].
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_3_2 : p150_x_or_y_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hi_next : i + 1 <= n_pre).
  { pose proof (Z.mul_quot_le n_pre i) as Hmul_quot.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    assert (Hi_nonzero : i <> 0) by lia.
    specialize (Hmul_quot Hn_nonneg Hi_nonzero).
    destruct Hmul_quot as [_ Hmul_quot].
    nia. }
  split_pure_spatial.
  - cancel emp.
  - split_pures; try solve [dump_pre_spatial; lia].
    + dump_pre_spatial.
      intros Hisp k Hk.
      destruct Hk as [Hk_low Hk_high].
      assert (k < i \/ k = i) as Hcase by lia.
      destruct Hcase as [Hlt | Heq].
      * apply (H11 Hisp k).
        lia.
      * subst k.
        exact H.
    + dump_pre_spatial.
      intros Hisp.
      destruct (H12 Hisp) as [k_old [[Hk_low Hk_high] Hk_rem]].
      exists k_old.
      split; [lia | exact Hk_rem].
Qed.
