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
From SimpleC.EE.CAV.verify_20260620_19101920260_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

Lemma proof_of_p094_skjkasdkd_safety_wit_6 : p094_skjkasdkd_safety_wit_6.
Proof.
  pre_process.
  unfold prime_scan_state in H7.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  pre_process.
  unfold prime_scan_state in H8.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  destruct H9 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & Hrest).
  pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hdiv_bound].
  entailer!.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  destruct H9 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & Hrest).
  pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hdiv_bound].
  entailer!.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_18 : p094_skjkasdkd_safety_wit_18.
Proof.
  pre_process.
  unfold digit_sum_state in H5.
  destruct H5 as (Horig_range & fuel & Hcur_nonneg & Hsum_nonneg & Hcur_bound & Hsum_bound & Hsum_eq).
  destruct fuel as [|fuel'].
  - simpl in Hcur_bound. lia.
  - simpl in Hsum_bound.
    destruct (Z.leb largest 0) eqn:Hleb.
    { apply Z.leb_le in Hleb. lia. }
    assert (Hdigits_nonneg:
      forall n f, 0 <= n -> 0 <= sum_digits_fuel n f).
    { intros n f.
      revert n.
      induction f as [|f IH]; intros n Hn; simpl; [lia|].
      destruct (Z.leb n 0) eqn:Hnleb; [lia|].
      pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Hmod.
      assert (Hdiv_nonneg: 0 <= n / 10) by (apply Z.div_pos; lia).
      specialize (IH (n / 10) Hdiv_nonneg).
      lia. }
    pose proof (Hdigits_nonneg (largest / 10) fuel' ltac:(apply Z.div_pos; lia)).
    pose proof (Z.mod_pos_bound largest 10 ltac:(lia)).
    entailer!.
    all: rewrite Z.rem_mod_nonneg by lia; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  unfold largest_prime_prefix.
  entailer!.
  left.
  split; [lia |].
  intros k Hk; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  unfold prime_scan_state.
  entailer!.
  apply H6. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  destruct H9 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & Hscan).
  pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hquot_bound].
  assert (Hjltx: j < x) by nia.
  unfold prime_scan_state.
  entailer!.
  exists j.
  repeat split; try lia.
  rewrite <- Z.rem_mod_nonneg by lia.
  exact H.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Proof.
  pre_process.
  unfold prime_scan_state in H9.
  destruct H9 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & (Hscan_div & Hscan_comp)).
  pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hquot_bound].
  set (q := x ÷ j) in *.
  assert (Hjlex: j <= x) by nia.
  unfold prime_scan_state.
  entailer!.
  - intros Hprime d Hd.
    assert (d < j \/ d = j) by lia.
    destruct H9 as [Hdlt | Heq].
    + apply Hscan_div; try lia.
    + subst d.
      rewrite <- Z.rem_mod_nonneg by lia.
      exact H.
  - intros Hprime0.
    destruct (Hscan_comp Hprime0) as [d [Hd_range [Hd_lt Hd_mod]]].
    exists d.
    repeat split; try lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Proof.
  pre_process.
  unfold prime_scan_state in H8.
  destruct H8 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & Hscan_div & Hscan_comp).
  assert (Hprime_x: Znumtheory.prime x).
  { apply Znumtheory.prime_alt.
    split; [lia |].
    intros d Hd_range Hdiv.
    pose proof (Znumtheory.Zdivide_mod x d Hdiv) as Hmod.
        destruct (Z_lt_ge_dec d j) as [Hdlt | Hdge].
    - exact (Hscan_div H9 d ltac:(lia) Hmod).
        - assert (Hjpos: 0 < j) by lia.
          assert (Hdpos: 0 < d) by lia.
          destruct Hdiv as [q Hq].
          assert (Hqpos: 0 < q) by nia.
          assert (q <= x ÷ j).
          { apply Z.quot_le_lower_bound; try lia.
            replace x with (q * d) by (symmetry; exact Hq).
            rewrite (Z.mul_comm j q).
            apply Z.mul_le_mono_nonneg_l; lia. }
      assert (Hqlt: q < j) by lia.
      assert (Hqlo: 2 <= q).
      { destruct (Z_lt_ge_dec q 2) as [Hqsmall | Hqge]; [|lia].
        assert (q = 1) by lia.
        subst q. nia. }
      assert (Hqdiv: (q | x)).
      { exists d. rewrite Hq. ring. }
      pose proof (Znumtheory.Zdivide_mod x q Hqdiv) as Hqmod.
      exact (Hscan_div H9 q ltac:(lia) Hqmod). }
  unfold largest_prime_prefix in H5.
  destruct H5 as (Hi_range & Hlargest_range & Hprefix).
  unfold largest_prime_prefix.
  entailer!.
  right.
  split; [exact Hprime_x |].
  split.
  - exists i. split; [lia | exact H6].
  - intros k Hk Hprime_k.
    assert (Hk_cases: k < i \/ k = i) by lia.
    destruct Hk_cases as [Hklt | Hkeq].
    + destruct Hprefix as [[Hlargest0 Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
      * exfalso. exact (Hnone k ltac:(lia) Hprime_k).
      * assert (Znth k lv 0 <= largest) by (apply Hmax; [lia | exact Hprime_k]).
        lia.
    + subst k. rewrite <- H6. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Proof.
  pre_process.
  unfold prime_scan_state in H8.
  destruct H8 as ((Hxlo & Hxhi) & (Hjlo & Hjhi) & Hprime_range & (Hscan_div & Hscan_comp)).
  assert (Hnotprime_x: ~ Znumtheory.prime x).
  { intros Hprime_x.
    destruct (Hscan_comp H9) as [d [Hd_range [Hd_lt Hd_mod]]].
    assert (Hdiv: (d | x)) by (apply Z.mod_divide; lia).
    pose proof (Znumtheory.prime_divisors x Hprime_x d Hdiv) as Hcases.
    lia. }
  unfold largest_prime_prefix in H5.
  destruct H5 as (Hi_range & Hlargest_range & Hprefix).
  unfold largest_prime_prefix.
  entailer!.
  destruct Hprefix as [[Hlargest0 Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
  - left.
    split; [exact Hlargest0 |].
    intros k Hk Hprime_k.
    assert (Hk_cases: k < i \/ k = i) by lia.
    destruct Hk_cases as [Hklt | Hkeq].
    + exact (Hnone k ltac:(lia) Hprime_k).
    + subst k. rewrite <- H6 in Hprime_k. contradiction.
  - right.
    split; [exact Hlargest_prime |].
    split.
    + exists k0. split; [lia | exact Hk0_eq].
    + intros k Hk Hprime_k.
      assert (Hk_cases: k < i \/ k = i) by lia.
      destruct Hk_cases as [Hklt | Hkeq].
      * apply Hmax; [lia | exact Hprime_k].
      * subst k. rewrite <- H6 in Hprime_k. contradiction.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_3 : p094_skjkasdkd_entail_wit_4_3.
Proof.
  pre_process.
  unfold largest_prime_prefix in H6.
  destruct H6 as (Hi_range & Hlargest_range & Hprefix).
  unfold largest_prime_prefix.
  entailer!.
  destruct Hprefix as [[Hlargest0 Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
  - left.
    split; [exact Hlargest0 |].
    intros k Hk Hprime_k.
    assert (Hk_cases: k < i \/ k = i) by lia.
    destruct Hk_cases as [Hklt | Hkeq].
    + exact (Hnone k ltac:(lia) Hprime_k).
    + subst k. pose proof (Znumtheory.prime_ge_2 _ Hprime_k). lia.
  - right.
    split; [exact Hlargest_prime |].
    split.
    + exists k0. split; [lia | exact Hk0_eq].
    + intros k Hk Hprime_k.
      assert (Hk_cases: k < i \/ k = i) by lia.
      destruct Hk_cases as [Hklt | Hkeq].
      * apply Hmax; [lia | exact Hprime_k].
      * subst k. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_4 : p094_skjkasdkd_entail_wit_4_4.
Proof.
  pre_process.
  unfold largest_prime_prefix in H7.
  destruct H7 as (Hi_range & Hlargest_range & Hprefix).
  unfold largest_prime_prefix.
  entailer!.
  destruct Hprefix as [[Hlargest0 Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
  - left.
    split; [exact Hlargest0 |].
    intros k Hk Hprime_k.
    assert (Hk_cases: k < i \/ k = i) by lia.
    destruct Hk_cases as [Hklt | Hkeq].
    + exact (Hnone k ltac:(lia) Hprime_k).
    + subst k. pose proof (Znumtheory.prime_ge_2 _ Hprime_k). lia.
  - right.
    split; [exact Hlargest_prime |].
    split.
    + exists k0. split; [lia | exact Hk0_eq].
    + intros k Hk Hprime_k.
      assert (Hk_cases: k < i \/ k = i) by lia.
      destruct Hk_cases as [Hklt | Hkeq].
      * apply Hmax; [lia | exact Hprime_k].
      * subst k. pose proof (Znumtheory.prime_ge_2 _ Hprime_k). lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_5 : p094_skjkasdkd_entail_wit_5.
Proof.
  pre_process.
  assert (Hi_eq: i = lst_size_pre) by lia.
  subst i.
  unfold largest_prime_prefix in H5.
  destruct H5 as (Hi_range & Hlargest_range & Hprefix).
  assert (Hsum_digits_bound:
    forall p f n,
      0 <= n < 10 ^ Z.of_nat p ->
      sum_digits_fuel n f <= 9 * Z.of_nat p).
  { induction p as [|p IH]; intros f n Hn.
    - assert (n = 0) by (simpl in Hn; lia).
      subst n. destruct f; simpl; lia.
    - destruct f as [|f']; simpl; [lia|].
      destruct (Z.leb n 0) eqn:Hnleb; [lia|].
      pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Hmod.
      assert (Hdiv_bound: 0 <= n / 10 < 10 ^ Z.of_nat p).
      { split; [apply Z.div_pos; lia|].
        apply Z.div_lt_upper_bound; try lia.
        rewrite <- Z.pow_succ_r by (apply Nat2Z.is_nonneg).
        replace (Z.succ (Z.of_nat p)) with (Z.of_nat (S p)) by lia.
        lia. }
      specialize (IH f' (n / 10) Hdiv_bound).
      replace (Z.of_nat (S p)) with (Z.of_nat p + 1) by lia.
      lia. }
  Exists largest.
  unfold digit_sum_state.
  entailer!.
  exists (Z.to_nat largest).
  repeat split; try lia.
  - rewrite Z2Nat.id by lia.
    apply Z.pow_gt_lin_r; lia.
  - apply (Z.le_trans _ (9 * Z.of_nat 10)).
    + apply Hsum_digits_bound.
      split; [lia|].
      replace (10 ^ Z.of_nat 10) with 10000000000 by reflexivity.
      lia.
    + lia.
  - unfold largest_prime_prefix.
    repeat split; try lia.
    exact Hprefix.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Proof.
  pre_process.
  unfold digit_sum_state in H5.
  destruct H5 as (Horig_range & fuel & Hcur_nonneg & Hsum_nonneg & Hcur_bound & Hsum_bound & Hsum_eq).
  destruct fuel as [|fuel'].
  { simpl in Hcur_bound. lia. }
  simpl in Hsum_bound, Hsum_eq.
  destruct (Z.leb largest 0) eqn:Hleb; [apply Z.leb_le in Hleb; lia|].
  Exists original_largest_2.
  unfold digit_sum_state.
  entailer!.
  exists fuel'.
  repeat split.
  - rewrite Z.quot_div_nonneg by lia.
    apply Z.div_pos; lia.
  - pose proof (Z.rem_bound_pos largest 10 ltac:(lia) ltac:(lia)).
    lia.
  - rewrite Z.quot_div_nonneg by lia.
    apply Z.div_lt_upper_bound; try lia.
    rewrite <- Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    replace (Z.succ (Z.of_nat fuel')) with (Z.of_nat (S fuel')) by lia.
    lia.
  - rewrite Z.quot_div_nonneg by lia.
    rewrite Z.rem_mod_nonneg by lia.
    lia.
  - rewrite Z.quot_div_nonneg by lia.
    rewrite Z.rem_mod_nonneg by lia.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Proof.
  pre_process.
  unfold digit_sum_state in H5.
  destruct H5 as (Horig_range & fuel & Hcur_nonneg & Hsum_nonneg & Hcur_bound & Hsum_bound & Hsum_eq).
  assert (Hlargest0: largest = 0) by lia.
  subst largest.
  assert (Hzero_fuel: sum_digits_fuel 0 fuel = 0).
  { destruct fuel; simpl; lia. }
  rewrite Hzero_fuel in Hsum_eq.
  assert (Hsum_total: sum = sum_digits_fuel original_largest (Z.to_nat original_largest)) by lia.
  assert (HZnth_In:
    forall k, 0 <= k < Zlength lv -> In (Znth k lv 0) lv).
  { intros k Hk.
    unfold Znth.
    apply nth_In.
    rewrite Zlength_correct in Hk.
    lia. }
  assert (Hdigit_rel_enough:
    forall f n,
      0 <= n < 10 ^ Z.of_nat f ->
      digit_sum_rel n (sum_digits_fuel n f)).
  { induction f as [|f IH]; intros n Hn.
    - simpl in Hn.
      assert (n = 0) by lia.
      subst n. simpl. constructor. lia.
    - simpl.
      destruct (Z.leb n 0) eqn:Hnleb.
      + apply Z.leb_le in Hnleb.
        constructor. lia.
      + apply Z.leb_gt in Hnleb.
        apply digit_sum_rel_step; [lia|].
        apply IH.
        split; [apply Z.div_pos; lia|].
        apply Z.div_lt_upper_bound; try lia.
        rewrite <- Z.pow_succ_r by (apply Nat2Z.is_nonneg).
        replace (Z.succ (Z.of_nat f)) with (Z.of_nat (S f)) by lia.
        lia. }
  assert (Hdigit_original:
    digit_sum_rel original_largest
      (sum_digits_fuel original_largest (Z.to_nat original_largest))).
  { apply Hdigit_rel_enough.
    rewrite Z2Nat.id by lia.
    split; [lia|].
    apply Z.pow_gt_lin_r; lia. }
  unfold largest_prime_prefix in H4.
  destruct H4 as (Hi_range & Hlargest_range & Hprefix).
  unfold problem_94_spec.
  entailer!.
  destruct Hprefix as [[Horig_zero Hnone] | [Horig_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
  - right.
    split.
    + intros x Hin Hprime_x.
      destruct (@In_nth Z lv x 0 Hin) as [n [Hn Hnth]].
      specialize (Hnone (Z.of_nat n)).
      assert (Hrange: 0 <= Z.of_nat n < lst_size_pre).
      { rewrite H1. rewrite Zlength_correct. lia. }
      specialize (Hnone Hrange).
      unfold Znth in Hnone.
      rewrite Nat2Z.id in Hnone.
      rewrite Hnth in Hnone.
      exact (Hnone Hprime_x).
    + subst original_largest.
      simpl in Hsum_total.
      lia.
  - left.
    exists original_largest.
    split.
    + rewrite Hk0_eq.
      apply HZnth_In. lia.
    + split; [exact Horig_prime|].
      split.
      * intros p' Hin Hprime_p'.
        destruct (@In_nth Z lv p' 0 Hin) as [n [Hn Hnth]].
        specialize (Hmax (Z.of_nat n)).
        assert (Hrange: 0 <= Z.of_nat n < lst_size_pre).
        { rewrite H1. rewrite Zlength_correct. lia. }
        specialize (Hmax Hrange).
        unfold Znth in Hmax.
        rewrite Nat2Z.id in Hmax.
        rewrite Hnth in Hmax.
        exact (Hmax Hprime_p').
      * rewrite Hsum_total.
        exact Hdigit_original.
Qed.
