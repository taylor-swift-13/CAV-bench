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
From SimpleC.EE.CAV.verify_20260705_06220918317_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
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
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [Hx [Hj [_ [_ _]]]]
    end.
    change (Z.rem x j <> 0) in H.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hquotrem.
    pose proof (Z.rem_bound_pos x j ltac:(lia) ltac:(lia)) as Hrem.
    destruct Hrem as [Hrem_nonneg Hrem_lt].
    assert (Hrem_pos : 0 < Z.rem x j) by lia.
    assert (Hj_nonneg : 0 <= j) by lia.
    pose proof (Z.mul_le_mono_nonneg_r j (x ÷ j) j Hj_nonneg H0) as Hj_sq_le_quot.
    assert (Hj_sq1_le_x : j * j + 1 <= x) by nia.
    assert (Hj1_le_x : j + 1 <= x) by nia.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [Hx [Hj [_ [_ _]]]]
    end.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hquotrem.
    pose proof (Z.rem_bound_pos x j ltac:(lia) ltac:(lia)) as Hrem.
    destruct Hrem as [Hrem_nonneg Hrem_lt].
    change (Z.rem x j = 0) in H.
    assert (Hj_nonneg : 0 <= j) by lia.
    pose proof (Z.mul_le_mono_nonneg_r j (x ÷ j) j Hj_nonneg H0) as Hj_sq_le_quot.
    assert (Hj_sq_le_x : j * j <= x) by nia.
    assert (Hj1_le_x : j + 1 <= x) by nia.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [_ [Hj [_ [_ _]]]]
    end.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_18 : p094_skjkasdkd_safety_wit_18.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hdigits_nonneg : forall n fuel, 0 <= sum_digits_fuel n fuel).
    { intros n fuel. revert n.
      induction fuel as [|fuel IH]; intros n; simpl.
      - lia.
      - destruct (Z.leb_spec n 0).
        + lia.
        + specialize (IH (n / 10)).
          pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Hmod.
          destruct Hmod as [Hmod_nonneg _].
          lia. }
    match goal with
    | Hds : digit_sum_state _ _ _ |- _ =>
        unfold digit_sum_state in Hds;
        destruct Hds as [_ [fuel [Hlargest_nonneg [Hsum_nonneg [Hpow [Hsum_le _]]]]]]
    end.
    destruct fuel as [|fuel'].
    + simpl in Hpow. lia.
    + simpl in Hsum_le.
      rewrite Z.rem_mod_nonneg by lia.
      destruct (largest <=? 0) eqn:Hleb.
      * apply Z.leb_le in Hleb. lia.
      * pose proof (Hdigits_nonneg (largest / 10) fuel') as Htail_nonneg.
        lia.
  - dump_pre_spatial.
    match goal with
    | Hds : digit_sum_state _ _ _ |- _ =>
        unfold digit_sum_state in Hds;
        destruct Hds as [_ [fuel [Hlargest_nonneg [Hsum_nonneg _]]]]
    end.
    rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound largest 10 ltac:(lia)) as Hmod.
    lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_prime_prefix.
      rewrite <- H1.
      repeat split; try lia.
      left. split; [lia |].
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    dump_pre_spatial.
    pose proof (H6 i) as Hrange.
    rewrite <- H4 in Hrange.
    specialize (Hrange ltac:(lia)).
    unfold prime_scan_state.
    destruct Hrange as [_ Hx_hi].
    repeat split; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [Hx [Hj [Hprime_range [Hnodiv Hdiv]]]]
    end.
    destruct Hx as [Hx_lo Hx_hi].
    destruct Hj as [Hj_lo Hj_hi].
    unfold prime_scan_state.
    repeat split; try lia.
    assert (Hx_nonneg : 0 <= x) by lia.
    assert (Hj_pos : 0 < j) by lia.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos x j Hx_nonneg Hj_pos) as Hrem.
    destruct Hrem as [Hrem_nonneg _].
    assert (Hj_le_x : j <= x) by nia.
    lia.
    intros _.
    exists j.
    split; [lia |].
    split.
    + assert (Hquot_pos : 0 < x ÷ j) by lia.
      assert (Hj_lt_x : j < x).
      { pose proof (Z.quot_rem x j ltac:(lia)) as Hqr'.
        rewrite H in Hqr'.
        nia. }
      lia.
    + apply Z.rem_mod_eq_0; [lia | exact H].
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    dump_pre_spatial.
    match goal with
    | Hscan : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hscan;
        destruct Hscan as [Hx [Hj [Hprime_range [Hnodiv Hdiv]]]]
    end.
    destruct Hx as [Hx_lo Hx_hi].
    destruct Hj as [Hj_lo Hj_hi].
    destruct Hprime_range as [Hprime_lo Hprime_hi].
    assert (Hx_nonneg : 0 <= x) by lia.
    assert (Hj_pos : 0 < j) by lia.
    pose proof (Z.quot_rem x j ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos x j Hx_nonneg Hj_pos) as Hrem.
    destruct Hrem as [Hrem_nonneg _].
    assert (Hj_le_x : j <= x) by nia.
    unfold prime_scan_state.
    repeat split; try lia.
    + intros Hprime_nonzero d Hd.
      destruct (Z_lt_ge_dec d j).
      * apply Hnodiv; try exact Hprime_nonzero; lia.
      * assert (d = j) by lia.
        subst d.
        pose proof (Z.rem_mod_nonneg x j Hx_nonneg Hj_pos) as Hrem_eq.
        rewrite Hrem_eq in H.
        exact H.
    + intros Hprime_zero.
      destruct (Z.eq_dec prime 0) as [-> | Hprime_nz].
      * destruct (Hdiv eq_refl) as [d [Hd_range [Hd_lt Hd_mod]]].
        exists d.
        repeat split; try lia.
      * exfalso. apply Hprime_nz. exact Hprime_zero.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prime_scan_state in H10.
      destruct H10 as [Hx [Hj [_ [Hnodiv _]]]].
      destruct Hx as [Hx_lo Hx_hi].
      destruct Hj as [Hj_lo Hj_hi].
      assert (Hx_nonneg : 0 <= x) by lia.
      assert (Hj_pos : 0 < j) by lia.
      assert (Hprev_le_x :
        forall k, 0 <= k < i -> Znumtheory.prime (Znth k lv 0) -> Znth k lv 0 <= x).
      { intros k Hk Hprimek.
        unfold largest_prime_prefix in H7.
        destruct H7 as [_ [_ [[_ Hnoprime] | [_ [_ Hprev_max]]]]];
          [exfalso;
           assert (Hk_range : 0 <= k < i) by lia;
           apply (Hnoprime k Hk_range);
           exact Hprimek
          | assert (Hk_range : 0 <= k < i) by lia;
            assert (Znth k lv 0 <= largest) by (apply Hprev_max; [exact Hk_range | exact Hprimek]);
            lia].
      }
      assert (Hx_prime : Znumtheory.prime x).
      { apply Znumtheory.prime_alt.
        split; [lia |].
        intros n Hn Hdivn.
        destruct Hn as [Hn_lo Hn_hi].
        destruct (Z_lt_ge_dec n j) as [Hn_lt_j | Hn_ge_j].
        - specialize (Hnodiv H11 n ltac:(lia)).
          apply Hnodiv.
          apply Znumtheory.Zdivide_mod.
          exact Hdivn.
        - assert (Hx_lt_j2 : x < j * j).
          { pose proof H as Hquot'.
            pose proof (Zquot.Zquotrem_Zdiv_eucl_pos x j Hx_nonneg Hj_pos) as [Hquot_eq _].
            rewrite Hquot_eq in Hquot'.
            pose proof (Z.div_mod x j ltac:(lia)) as Hdivmod.
            pose proof (Z.mod_pos_bound x j ltac:(lia)) as [_ Hmod_lt].
            nia. }
          pose proof (Znumtheory.Zdivide_Zdiv_eq n x ltac:(lia) Hdivn) as Hxeq.
          pose proof (Znumtheory.Zdivide_Zdiv_lt_pos n x ltac:(lia) ltac:(lia) Hdivn) as [Hq_pos Hq_lt_x].
          assert (Hq_nonone : x / n <> 1).
          { intro Hq1. rewrite Hq1 in Hxeq. lia. }
          assert (Hq_ge2 : 2 <= x / n) by lia.
          assert (Hq_lt_j : x / n < j).
          { destruct (Z_lt_ge_dec (x / n) j) as [Hlt | Hge].
            - exact Hlt.
            - assert (x >= j * j) by nia.
              lia. }
          assert (Hqdiv : (x / n | x)).
          { exists n. nia. }
          match goal with
          | Hprime_nz : prime <> 0 |- _ =>
              specialize (Hnodiv Hprime_nz (x / n) ltac:(lia))
          end.
          pose proof (Znumtheory.Zdivide_mod x (x / n) Hqdiv) as Hmodq.
          contradiction.
      }
      unfold largest_prime_prefix.
      split.
      * rewrite <- H2.
        lia.
      * split.
        { lia. }
        { right.
          split; [exact Hx_prime |].
          split.
          { exists i. split; [lia | exact H8]. }
          intros k Hk Hprimek.
          assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
          - apply Hprev_le_x; [lia | exact Hprimek].
          - subst k.
            rewrite <- H8.
            lia. }
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_prime_prefix in H7.
      destruct H7 as [[Hi_lo Hi_hi] [Hlargest_range [[Hzero Hnoprime] | [Hlargest_prime [Hlargest_in Hprev_max]]]]].
      * unfold prime_scan_state in H10.
        destruct H10 as [Hx [_ [_ [_ Hdiv]]]].
        destruct Hx as [Hx_lo Hx_hi].
        assert (Hx_not_prime : ~ Znumtheory.prime x).
        { intro Hx_prime.
          destruct (Hdiv H11) as [d [Hd_range [Hd_lt Hd_mod]]].
          assert (Hd_div : (d | x)).
          { apply Z.mod_divide; lia. }
          pose proof (Znumtheory.prime_divisors x Hx_prime d Hd_div) as Hd_cases.
          lia.
        }
        unfold largest_prime_prefix.
        split.
        { rewrite <- H2. lia. }
        { split.
          { exact Hlargest_range. }
          { left. split; [exact Hzero |].
            intros k Hk.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hnoprime; lia.
            - subst k. intro Hprimek.
              apply Hx_not_prime.
              rewrite H8.
              exact Hprimek. } }
      * unfold prime_scan_state in H10.
        destruct H10 as [Hx [_ [_ [_ Hdiv]]]].
        destruct Hx as [Hx_lo Hx_hi].
        assert (Hx_not_prime : ~ Znumtheory.prime x).
        { intro Hx_prime.
          destruct (Hdiv H11) as [d [Hd_range [Hd_lt Hd_mod]]].
          assert (Hd_div : (d | x)).
          { apply Z.mod_divide; lia. }
          pose proof (Znumtheory.prime_divisors x Hx_prime d Hd_div) as Hd_cases.
          lia.
        }
        unfold largest_prime_prefix.
        split.
        { rewrite <- H2. lia. }
        { split.
          { exact Hlargest_range. }
          { right. split; [exact Hlargest_prime |].
            split.
            { destruct Hlargest_in as [k [Hk_range Hk_eq]].
              exists k. split; [lia | exact Hk_eq]. }
            intros k Hk Hprimek.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hprev_max; [lia | exact Hprimek].
            - subst k. exfalso.
              apply Hx_not_prime.
              rewrite H8.
              exact Hprimek. } }
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_3 : p094_skjkasdkd_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_prime_prefix in H8.
      destruct H8 as [[Hi_lo Hi_hi] [Hlargest_range [[Hzero Hnoprime] | [Hlargest_prime [Hlargest_in Hprev_max]]]]].
      { unfold largest_prime_prefix.
        split.
        { rewrite <- H3. lia. }
        { split.
          { exact Hlargest_range. }
          { left. split; [exact Hzero |].
            intros k Hk.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hnoprime; lia.
            - subst k. intro Hprimek.
              pose proof (Znumtheory.prime_ge_2 _ Hprimek) as Hprime_ge2.
              match goal with
              | Hcur_le : Znth i lv 0 <= largest |- _ => lia
              end. } } }
      { unfold largest_prime_prefix.
        split.
        { rewrite <- H3. lia. }
        { split.
          { exact Hlargest_range. }
          { right. split; [exact Hlargest_prime |].
            split.
            { destruct Hlargest_in as [k [Hk_range Hk_eq]].
              exists k. split; [lia | exact Hk_eq]. }
            intros k Hk Hprimek.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hprev_max; [lia | exact Hprimek].
            - subst k.
              match goal with
              | Hcur_le : Znth i lv 0 <= largest |- _ => exact Hcur_le
              end. } } }
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_4 : p094_skjkasdkd_entail_wit_4_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_prime_prefix in H9.
      destruct H9 as [[Hi_lo Hi_hi] [Hlargest_range [[Hzero Hnoprime] | [Hlargest_prime [Hlargest_in Hprev_max]]]]].
      { unfold largest_prime_prefix.
        split.
        { rewrite <- H4. lia. }
        { split.
          { exact Hlargest_range. }
          { left. split; [exact Hzero |].
            intros k Hk.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hnoprime; lia.
            - subst k. intro Hprimek.
              pose proof (Znumtheory.prime_ge_2 _ Hprimek) as Hprime_ge2.
              match goal with
              | Hcur_small : Znth i lv 0 <= 1 |- _ => lia
              end. } } }
      { unfold largest_prime_prefix.
        split.
        { rewrite <- H4. lia. }
        { split.
          { exact Hlargest_range. }
          { right. split; [exact Hlargest_prime |].
            split.
            { destruct Hlargest_in as [k [Hk_range Hk_eq]].
              exists k. split; [lia | exact Hk_eq]. }
            intros k Hk Hprimek.
            assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
            - apply Hprev_max; [lia | exact Hprimek].
            - subst k.
              pose proof (Znumtheory.prime_ge_2 _ Hprimek) as Hprime_ge2.
              match goal with
              | Hcur_small : Znth i lv 0 <= 1 |- _ => lia
              end. } } }
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_5 : p094_skjkasdkd_entail_wit_5.
Proof.
  pre_process.
  Exists largest.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi_eq : i = lst_size_pre) by lia.
      rewrite <- Hi_eq.
      exact H7.
    + dump_pre_spatial.
      assert (Hi_eq : i = lst_size_pre) by lia.
      pose proof H7 as Hprefix.
      unfold largest_prime_prefix in H7.
      destruct H7 as [_ [Hlargest_range _]].
      assert (Hsum_bound : forall n fuel, 0 <= sum_digits_fuel n fuel <= 9 * Z.of_nat fuel).
      { intros n fuel. revert n.
        induction fuel as [|fuel IHfuel]; intros n; simpl.
        - lia.
        - destruct (Z.leb_spec n 0).
          + lia.
          + specialize (IHfuel (n / 10)).
            pose proof (Z.mod_pos_bound n 10 ltac:(lia)) as Hmod.
            destruct Hmod as [Hmod_nonneg Hmod_lt].
            assert (Hmod_le : n mod 10 <= 9) by lia.
            destruct IHfuel as [IHlo IHhi].
            replace (9 * Z.of_nat (S fuel)) with (9 + 9 * Z.of_nat fuel) by lia.
            split.
            * apply Z.add_nonneg_nonneg; lia.
            * eapply Z.le_trans.
              -- apply Z.add_le_mono; eauto.
              -- lia. }
      assert (Hfuel_enough :
        forall fuel n m,
          0 <= n < 10 ^ Z.of_nat fuel ->
          (fuel <= m)%nat ->
          sum_digits_fuel n m = sum_digits_fuel n fuel).
      { induction fuel as [|fuel IHfuel]; intros n m Hrange Hle.
        - assert (n = 0) by lia. subst n.
          destruct m; simpl.
          + reflexivity.
          + destruct (Z.leb_spec 0 0); reflexivity || lia.
        - destruct m as [|m']; [lia |].
          destruct Hrange as [Hn_nonneg Hn_bound].
          simpl.
          destruct (Z.leb_spec n 0) as [Hn_nonpos | Hn_pos].
          + lia.
          + assert (Hrange' : 0 <= n / 10 < 10 ^ Z.of_nat fuel).
            { split.
              - apply Z.div_pos; lia.
              - assert (Hbound' : n < 10 * 10 ^ Z.of_nat fuel).
                { replace (Z.of_nat (S fuel)) with (Z.of_nat fuel + 1) in Hn_bound by lia.
                  rewrite Z.pow_add_r in Hn_bound by lia.
                  simpl in Hn_bound.
                  lia. }
                apply (Z.div_lt_upper_bound n 10 (10 ^ Z.of_nat fuel)); lia. }
            rewrite (IHfuel (n / 10) m' Hrange') by lia.
            reflexivity. }
      unfold digit_sum_state.
      split.
      * exact Hlargest_range.
      * destruct (Z.eq_dec largest 0) as [-> | Hlargest_nz].
        { exists 0%nat. simpl. repeat split; lia. }
        { destruct (Z_lt_ge_dec largest 10) as [Hsmall | Hbig].
          - exists 1%nat.
            split; [lia |].
            split; [lia |].
            split.
            { change (10 ^ Z.of_nat 1) with 10. lia. }
            split.
            { simpl.
              destruct (largest <=? 0) eqn:Hleb.
              - apply Z.leb_le in Hleb. lia.
              - pose proof (Z.mod_pos_bound largest 10 ltac:(lia)) as Hmod.
                lia. }
            { pose proof (Hfuel_enough 1%nat largest (Z.to_nat largest)) as Heq_fuel.
              assert (Hrange : 0 <= largest < 10 ^ Z.of_nat 1).
              { change (10 ^ Z.of_nat 1) with 10. lia. }
              assert (Hle_fuel : (1 <= Z.to_nat largest)%nat).
              { apply Nat2Z.inj_le.
                simpl.
                rewrite Z2Nat.id by lia.
                lia. }
              specialize (Heq_fuel Hrange Hle_fuel).
              simpl.
              symmetry.
              exact Heq_fuel. }
          - exists 10%nat.
            split; [lia |].
            split; [lia |].
            split.
            { change (10 ^ Z.of_nat 10) with 10000000000. lia. }
            split.
            { destruct (Hsum_bound largest 10%nat) as [_ Hbound].
              simpl in Hbound.
              assert (Hbound90 : sum_digits_fuel largest 10 <= 90) by exact Hbound.
              lia. }
            { pose proof (Hfuel_enough 10%nat largest (Z.to_nat largest)) as Heq_fuel.
              assert (Hrange : 0 <= largest < 10 ^ Z.of_nat 10).
              { change (10 ^ Z.of_nat 10) with 10000000000. lia. }
              assert (Hle_fuel : (10 <= Z.to_nat largest)%nat).
              { apply Nat2Z.inj_le.
                rewrite Z2Nat.id by lia.
                lia. }
              specialize (Heq_fuel Hrange Hle_fuel).
              symmetry.
              exact Heq_fuel. } }
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Proof.
  pre_process.
  Exists origin_2.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; tauto).
    dump_pre_spatial.
    unfold digit_sum_state in *.
    destruct H7 as [Horigin [fuel [Hcur_nonneg [Hsum_nonneg [Hpow [Hsum_le Heq]]]]]].
    split; [exact Horigin |].
    destruct fuel as [|fuel'].
    + simpl in Hpow. lia.
    + exists fuel'.
      simpl in Hsum_le, Heq.
      destruct (largest <=? 0) eqn:Hleb.
      * apply Z.leb_le in Hleb. lia.
      * pose proof (Zquot.Zquotrem_Zdiv_eucl_pos largest 10 ltac:(lia) ltac:(lia)) as [Hquot_eq Hrem_eq].
        rewrite Hquot_eq, Hrem_eq.
        repeat split.
        -- apply Z.div_pos; lia.
        -- pose proof (Z.mod_pos_bound largest 10 ltac:(lia)) as Hmod.
           lia.
        -- assert (Hpow' : largest < 10 * 10 ^ Z.of_nat fuel').
           { replace (Z.of_nat (S fuel')) with (Z.of_nat fuel' + 1) in Hpow by lia.
             rewrite Z.pow_add_r in Hpow by lia.
             simpl in Hpow.
             lia. }
           apply (Z.div_lt_upper_bound largest 10 (10 ^ Z.of_nat fuel')); lia.
        -- lia.
        -- lia.
Qed.

Lemma proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Proof. Admitted. 
