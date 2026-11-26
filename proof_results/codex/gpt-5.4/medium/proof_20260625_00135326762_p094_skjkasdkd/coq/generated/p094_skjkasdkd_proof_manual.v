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
From SimpleC.EE.CAV.proof_20260625_00135326762_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  match goal with
  | Hrange : list_nonneg_int_range ?lv,
    Hi0 : 0 <= ?i,
    Hi1 : ?i < ?n,
    Hlen : ?n = Zlength ?lv |- _ =>
      assert (Hxrange : 0 <= Znth i lv 0 <= INT_MAX)
        by (apply Hrange; rewrite <- Hlen; lia)
  end.
  destruct Hxrange as [_ Hxle].
  assert (Hjjx : j * j <= x).
  {
    assert (Hdivmul : j * (x ÷ j) <= x).
    {
      pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hdivmul].
      exact Hdivmul.
    }
    eapply Z.le_trans; [| exact Hdivmul].
    apply Z.mul_le_mono_nonneg_l.
    - lia.
    - exact H0.
  }
  assert (Hj1 : j + 1 <= j * j) by nia.
  assert (Hxle' : x <= INT_MAX) by (rewrite H8; exact Hxle).
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  match goal with
  | Hrange : list_nonneg_int_range ?lv,
    Hi0 : 0 <= ?i,
    Hi1 : ?i < ?n,
    Hlen : ?n = Zlength ?lv |- _ =>
      assert (Hxrange : 0 <= Znth i lv 0 <= INT_MAX)
        by (apply Hrange; rewrite <- Hlen; lia)
  end.
  destruct Hxrange as [_ Hxle].
  assert (Hjjx : j * j <= x).
  {
    assert (Hdivmul : j * (x ÷ j) <= x).
    {
      pose proof (Z.mul_quot_le x j ltac:(lia) ltac:(lia)) as [_ Hdivmul].
      exact Hdivmul.
    }
    eapply Z.le_trans; [| exact Hdivmul].
    apply Z.mul_le_mono_nonneg_l.
    - lia.
    - exact H0.
  }
  assert (Hj1 : j + 1 <= j * j) by nia.
  assert (Hxle' : x <= INT_MAX) by (rewrite H8; exact Hxle).
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_18 : p094_skjkasdkd_safety_wit_18.
Proof.
  pre_process.
  match goal with
  | Hstate : digit_sum_state _ _ _ |- _ =>
      unfold digit_sum_state in Hstate;
      destruct Hstate as [_ [fuel [Hcur [Hsum_nonneg [Hpow [Hsum_le Heq]]]]]]
  end.
  destruct fuel as [| fuel'].
  {
    simpl in Hpow.
    lia.
  }
  destruct (Z.leb_spec largest 0); [lia |].
  simpl in Hsum_le.
  assert (Hleb_false : (largest <=? 0) = false) by (apply Z.leb_gt; lia).
  rewrite Hleb_false in Hsum_le.
  assert (Hmod : 0 <= largest mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (Hquot_nonneg : 0 <= largest / 10) by (apply Z.div_pos; lia).
  assert (Hfuel_nonneg : forall n fuel, 0 <= n -> 0 <= sum_digits_fuel n fuel).
  {
    intros n fuel.
    revert n.
    induction fuel as [| fuel0 IH]; intros n Hn; simpl.
    - lia.
    - destruct (Z.leb_spec n 0); [lia |].
      assert (0 <= n / 10) by (apply Z.div_pos; lia).
      specialize (IH (n / 10) H10).
      assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      nia.
  }
  assert (Htail_nonneg : 0 <= sum_digits_fuel (largest / 10) fuel')
    by (apply Hfuel_nonneg; exact Hquot_nonneg).
  split_pures.
  - dump_pre_spatial.
    assert (Hupper' : sum + (largest mod 10) <= sum + (largest mod 10 + sum_digits_fuel (largest / 10) fuel'))
      by nia.
    assert (Hupper : sum + (largest mod 10) <= 100).
    {
      eapply Z.le_trans; [exact Hupper' | exact Hsum_le].
    }
    lia.
  - dump_pre_spatial.
    assert (Hlower : 0 <= sum + (largest mod 10)) by nia.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold largest_prime_prefix.
      split; [lia |].
      split; [lia |].
      left; split; [reflexivity |].
      intros k Hk.
      lia.
    + unfold digit_sum_int_range; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold prime_scan_state.
      match goal with
      | Hrange : list_nonneg_int_range ?lv,
        Hi0 : 0 <= ?i,
        Hi1 : ?i < ?n,
        Hlen : ?n = Zlength ?lv |- _ =>
          assert (Hxrange : 0 <= Znth i lv 0 <= INT_MAX)
            by (apply Hrange; rewrite <- Hlen; lia)
      end.
      destruct Hxrange as [Hxnonneg Hxle].
      repeat split; try lia.
      * intros _. intros d Hd. lia.
      * intros Hfalse. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold prime_scan_state in *.
      destruct H10 as [Hxrange [Hjrange [Hprimerange [Hnodiv Hhasdiv]]]].
      repeat split; try lia.
      * intros Hfalse. lia.
      * intros _. exists j. repeat split; try lia.
        assert (Hjjx : j * j <= x).
        {
          eapply Z.le_trans.
          2: apply Z.mul_div_le; lia.
          apply Z.mul_le_mono_nonneg_r; lia.
        }
        assert (Hjltx : j < x) by nia.
        exact Hjltx.
      * apply Znumtheory.Zdivide_mod.
        exists (x / j). nia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold prime_scan_state in *.
      destruct H10 as [Hxrange [Hjrange [Hprimerange [Hnodiv Hhasdiv]]]].
      repeat split; try lia.
      * intros Hprime.
        intros d Hd.
        assert (Hdcase : d < j \/ d = j) by lia.
        destruct Hdcase as [Hdlt | ->].
        -- eapply Hnodiv; eauto; lia.
        -- exact H.
      * intros Hprime0.
        destruct (Hhasdiv Hprime0) as [d [Hd2 [Hdlt [Hdsmall Hdmod]]]].
        exists d. repeat split; try lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold largest_prime_prefix in *.
      destruct H10 as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] [[Hzero Hnoprime] | [Hprime_large [Hocc Hmax]]]]].
      match goal with
      | Hrange : list_nonneg_int_range ?lv,
        Hi0 : 0 <= ?i,
        Hi1 : ?i < ?n,
        Hlen : ?n = Zlength ?lv |- _ =>
          assert (Hxrange : 0 <= Znth i lv 0 <= INT_MAX)
            by (apply Hrange; rewrite <- Hlen; lia)
      end.
      destruct Hxrange as [Hxnonneg Hxle].
      assert (Hprime_x : prime x).
      {
        destruct (prime_dec x) as [Hp | Hnp]; [exact Hp |].
        exfalso.
        pose proof (not_prime_divide x) as Hnotprime.
        specialize (Hnotprime ltac:(lia) Hnp).
        destruct Hnotprime as [d [[Hd1 Hd2] Hddiv]].
        unfold prime_scan_state in H11.
        destruct H11 as [_ [_ [_ [Hnodiv _]]]].
        destruct (Z_lt_ge_dec d j) as [Hdltj | Hdgej].
        - pose proof (Znumtheory.Zdivide_mod _ _ Hddiv) as Hdmod.
          specialize (Hnodiv H12 d).
          assert (2 <= d < j) by lia.
          contradiction.
        - destruct Hddiv as [k Hk].
          assert (Hkpos : 0 < k) by nia.
          assert (Hkge2 : 2 <= k) by nia.
          assert (Hkdiv : k = x / d).
          { subst x. rewrite Z.mul_comm. apply Z.div_mul; lia. }
          assert (Hkltj : k < j).
          {
            subst k.
            eapply Z.lt_le_trans.
            1: lia.
            apply Z.div_le_compat_l; lia.
          }
          assert (Hxmodk : x mod k = 0).
          { subst x. rewrite Z.mul_comm. apply Z.mod_mul. lia. }
          specialize (Hnodiv H12 k).
          assert (2 <= k < j) by lia.
          contradiction.
      }
      split; [lia |].
      split; [lia |].
      right; split; [exact Hprime_x |].
      split.
      * exists i. split; [lia |].
        subst x. reflexivity.
      * intros k Hk Hkprime.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- destruct Hocc as [kw [Hkw_lt Hkw_eq]].
           specialize (Hmax k).
           nia.
        -- subst x. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold largest_prime_prefix in *.
      destruct H10 as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] [[Hzero Hnoprime] | [Hprime_large [Hocc Hmax]]]]].
      assert (Hnotprime_x : ~ prime x).
      {
        intro Hprime_x.
        unfold prime_scan_state in H11.
        destruct H11 as [_ [_ [_ [_ Hhasdiv]]]].
        destruct (Hhasdiv H12) as [d [Hd2 [Hdlt [Hdsmall Hdmod]]]].
        assert (Hddiv : (d | x)) by (apply Z.mod_divide; lia).
        pose proof (prime_divisors _ Hprime_x d Hddiv) as Hdivs.
        destruct Hdivs as [Hd | [Hd | [Hd | Hd]]]; lia.
      }
      split; [lia |].
      split; [lia |].
      destruct Hzero as [Hzero_eq Hzero_noprime].
      * left; split; [exact Hzero_eq |].
        intros k Hk.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hzero_noprime; lia.
        -- subst x. exact Hnotprime_x.
      * right; split; [exact Hprime_large |].
        split; [exact Hocc |].
        intros k Hk Hkprime.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hmax; lia.
        -- subst x. contradiction.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_3 : p094_skjkasdkd_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold largest_prime_prefix in *.
      destruct H9 as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] [[Hzero Hnoprime] | [Hprime_large [Hocc Hmax]]]]].
      split; [lia |].
      split; [lia |].
      destruct Hzero as [Hzero_eq Hzero_noprime].
      * left; split; [exact Hzero_eq |].
        intros k Hk.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hzero_noprime; lia.
        -- subst. lia.
      * right; split; [exact Hprime_large |].
        split; [exact Hocc |].
        intros k Hk Hkprime.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hmax; lia.
        -- subst. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_4 : p094_skjkasdkd_entail_wit_4_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split_pures.
    all: try assumption; try lia.
    + unfold largest_prime_prefix in *.
      destruct H10 as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] [[Hzero Hnoprime] | [Hprime_large [Hocc Hmax]]]]].
      assert (Hnotprime_x : ~ prime (Znth i lv 0)).
      { intro Hprime. pose proof (prime_ge_2 _ Hprime). lia. }
      split; [lia |].
      split; [lia |].
      destruct Hzero as [Hzero_eq Hzero_noprime].
      * left; split; [exact Hzero_eq |].
        intros k Hk.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hzero_noprime; lia.
        -- exact Hnotprime_x.
      * right; split; [exact Hprime_large |].
        split; [exact Hocc |].
        intros k Hk Hkprime.
        assert (Hcase : k < i \/ k = i) by lia.
        destruct Hcase as [Hklt | ->].
        -- apply Hmax; lia.
        -- contradiction.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_5 : p094_skjkasdkd_entail_wit_5.
Proof.
  pre_process.
  assert (Hstable :
    forall fuel extra n,
      0 <= n < 10 ^ (Z.of_nat fuel) ->
      sum_digits_fuel n (fuel + extra) = sum_digits_fuel n fuel).
  {
    induction fuel as [| fuel IH]; intros extra n Hn.
    - assert (n = 0) by lia. subst n. reflexivity.
    - simpl.
      rewrite Z.leb_gt by lia.
      rewrite Z.leb_gt by lia.
      f_equal.
      apply IH.
      assert (0 <= n / 10) by (apply Z.div_pos; lia).
      split; [exact H |].
      apply Z.div_lt_upper_bound; try lia.
      replace (10 ^ Z.of_nat (S fuel)) with (10 * 10 ^ Z.of_nat fuel) in Hn by simpl; lia.
  }
  assert (Hsum_bound :
    forall fuel n,
      0 <= n ->
      sum_digits_fuel n fuel <= 9 * Z.of_nat fuel).
  {
    induction fuel as [| fuel IH]; intros n Hn; simpl.
    - lia.
    - destruct (Z.leb_spec n 0); [lia |].
      assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 <= n / 10) by (apply Z.div_pos; lia).
      specialize (IH (n / 10) H0).
      lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - Exists largest.
    repeat split_pures.
    all: try assumption; try lia.
    + unfold digit_sum_state.
      split; [assumption |].
      destruct (Z.eq_dec largest 0) as [-> | Hnz].
      * exists 0%nat. simpl. lia.
      * destruct (Z_lt_ge_dec largest 10) as [Hsmall | Hlarge].
        -- exists 1%nat.
           destruct (Z.leb_spec largest 0); [lia |].
           simpl.
           rewrite Nat.add_0_r.
           repeat split; try lia.
           ++ rewrite Z2Nat.id by lia.
              apply Z.pow_gt_lin_r; lia.
           ++ replace (9 * Z.of_nat 1) with 9 by reflexivity.
              specialize (Hsum_bound 1 largest).
              simpl in Hsum_bound.
              nia.
           ++ rewrite Z2Nat.id by lia.
              symmetry.
              apply Hstable.
              split; [lia | simpl; lia].
        -- exists 10%nat.
           repeat split; try lia.
           ++ replace (Z.of_nat 10) with 10 by reflexivity.
              lia.
           ++ specialize (Hsum_bound 10 largest ltac:(lia)).
              replace (9 * Z.of_nat 10) with 90 in Hsum_bound by reflexivity.
              nia.
           ++ rewrite Z2Nat.id by lia.
              replace (Z.to_nat largest) with (10 + (Z.to_nat largest - 10))%nat by lia.
              symmetry.
              apply Hstable.
              replace (Z.of_nat 10) with 10 by reflexivity.
              split; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - Exists original_largest_2.
    repeat split_pures.
    all: try assumption; try lia.
    + unfold digit_sum_state in *.
      destruct H9 as [Horig [fuel [Hcur [Hsum_nonneg [Hpow [Hsum_le Heq]]]]]].
      split; [exact Horig |].
      destruct fuel as [| fuel'].
      * simpl in Hpow. lia.
      * exists fuel'.
        destruct (Z.leb_spec largest 0); [lia |].
        simpl in Hsum_le, Heq.
        repeat split.
        -- apply Z.div_pos; lia.
        -- lia.
        -- apply Z.div_lt_upper_bound; try lia.
           replace (10 ^ Z.of_nat (S fuel')) with (10 * 10 ^ Z.of_nat fuel') in Hpow by simpl.
           lia.
        -- lia.
        -- lia.
Qed.

Lemma proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - unfold problem_94_spec.
    unfold largest_prime_prefix in H8.
    unfold digit_sum_state in H10.
    destruct H8 as [[_ _] [[_ _] [[Hzero Hnoprime] | [Hprime_large [Hocc Hmax]]]]].
    destruct H10 as [_ [fuel [Hcur [Hsum_nonneg [_ [Hsum_le Heq]]]]]].
    assert (Hlargest0 : largest = 0) by lia.
    subst largest.
    destruct Hzero as [Horig0 Hnoprime_all].
    + right.
      split.
      * intros x HInx.
        apply Hnoprime_all.
        clear -HInx.
        induction lv as [| a tl IH]; simpl in *.
        -- contradiction.
        -- destruct HInx as [-> | HInx].
           ++ lia.
           ++ specialize (IH HInx). lia.
      * simpl in Heq.
        rewrite Z.leb_refl in Heq.
        subst original_largest.
        lia.
    + left.
      exists original_largest.
      repeat split; try assumption.
      * assert (Hsum_eq : sum = sum_digits_fuel original_largest (Z.to_nat original_largest)).
        {
          simpl in Heq.
          rewrite Z.leb_refl in Heq.
          lia.
        }
        subst sum.
        assert (Hdigits_rel :
          forall fuel n,
            0 <= n < 10 ^ (Z.of_nat fuel) ->
            digit_sum_rel n (sum_digits_fuel n fuel)).
        {
          induction fuel as [| fuel IH]; intros n Hn.
          - assert (n = 0) by lia. subst n. simpl. constructor; lia.
          - simpl.
            destruct (Z.leb_spec n 0).
            + constructor. lia.
            + apply digit_sum_rel_step; [lia |].
              apply IH.
              split.
              * apply Z.div_pos; lia.
              * apply Z.div_lt_upper_bound; try lia.
                replace (10 ^ Z.of_nat (S fuel)) with (10 * 10 ^ Z.of_nat fuel) in Hn by simpl.
                lia.
        }
        apply Hdigits_rel.
        rewrite Z2Nat.id by lia.
        split; [lia |].
        apply Z.pow_gt_lin_r; lia.
Qed.
