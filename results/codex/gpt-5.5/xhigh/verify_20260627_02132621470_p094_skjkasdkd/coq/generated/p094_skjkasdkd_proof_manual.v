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
From SimpleC.EE.CAV.verify_20260627_02132621470_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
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
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split_pures.
  - dump_pre_spatial. left; lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  pre_process.
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  split_pures.
  - dump_pre_spatial. left; lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (x ÷ j < x) by (apply Z.quot_lt; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (x ÷ j < x) by (apply Z.quot_lt; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_15 : p094_skjkasdkd_safety_wit_15.
Proof.
  pre_process.
  assert (Hsum_digits_fuel_nonneg :
            forall fuel n, 0 <= n -> 0 <= sum_digits_fuel n fuel).
  {
    induction fuel as [|fuel IH]; intros n Hn; simpl; try lia.
    destruct (Z.leb_spec n 0); try lia.
    assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (0 <= n / 10) by (apply Z.div_pos; lia).
    specialize (IH (n / 10) ltac:(lia)).
    lia.
  }
  unfold digit_sum_state in *.
  unfold digit_sum_int_range in *.
  match goal with
  | H : 0 <= original <= INT_MAX /\ exists fuel : nat, _ |- _ =>
      destruct H as [Horig_range [fuel [Hcurrent_nonneg [Hsum_nonneg [Hcurrent_pow [Hdigits_bound Hdigits_eq]]]]]]
  end.
  destruct fuel as [|fuel].
  - simpl in Hcurrent_pow. lia.
  - simpl in Hdigits_bound.
    destruct (Z.leb_spec largest 0); try lia.
    assert (Hremmod : Z.rem largest 10 = largest mod 10) by (apply Z.rem_mod_nonneg; lia).
    assert (0 <= sum_digits_fuel (largest / 10) fuel)
      by (apply Hsum_digits_fuel_nonneg; apply Z.div_pos; lia).
    assert (0 <= largest mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    split_pures; dump_pre_spatial; rewrite Hremmod; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold largest_prime_prefix.
    repeat split; try lia.
    left.
    split; [reflexivity | intros k Hk; lia].
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  assert (0 <= Znth i lv 0 <= INT_MAX).
  {
    match goal with
    | H : list_nonneg_int_range lv |- _ => apply H; lia
    end.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold prime_scan_state.
    repeat split; try lia; intros; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold prime_scan_state in *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assert (x ÷ j < x) by (apply Z.quot_lt; lia).
    repeat split; try lia.
    intros _.
    exists j.
    repeat split; try lia.
    rewrite <- Z.rem_mod_nonneg by lia.
    match goal with
    | H : Z.rem x j = 0 |- _ => exact H
    end.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold prime_scan_state in *.
    repeat match goal with H : _ /\ _ |- _ => destruct H end.
    assert (x ÷ j < x) by (apply Z.quot_lt; lia).
    assert (Hremmod : Z.rem x j = x mod j) by (apply Z.rem_mod_nonneg; lia).
    repeat split; try lia.
    + intros Hprime d Hd.
      assert (d < j \/ d = j) as [Hdlt | Hdeq] by lia.
      * match goal with
        | H : prime <> 0 -> forall d0 : Z, 2 <= d0 < j -> x mod d0 <> 0 |- _ =>
            apply (H Hprime d); lia
        end.
      * subst d.
        rewrite <- Hremmod.
        match goal with
        | H : Z.rem x j <> 0 |- _ => exact H
        end.
    + intros Hzero.
      match goal with
      | H : prime = 0 -> exists d : Z, 2 <= d < j /\ d < x /\ x mod d = 0 |- _ =>
          destruct (H Hzero) as [d [Hd_range [Hd_lt Hd_mod]]]
      end.
      exists d.
      repeat split; try lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Proof.
  pre_process.
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hprime_x : Znumtheory.prime x).
  {
    destruct (Znumtheory.prime_dec x) as [Hprime_x | Hnot_prime].
    - exact Hprime_x.
    - exfalso.
    destruct (Znumtheory.not_prime_divide x ltac:(lia) Hnot_prime)
      as [d [[Hd_gt1 Hd_lt_x] Hd_div_x]].
    assert (Hx_mod_d : x mod d = 0) by (apply Znumtheory.Zdivide_mod; exact Hd_div_x).
    match goal with
    | Hscan : prime <> 0 -> forall d0 : Z, 2 <= d0 < j -> x mod d0 <> 0,
      Hpnz : prime <> 0 |- _ =>
        destruct (Z_lt_ge_dec d j) as [Hd_lt_j | Hj_le_d];
        [ specialize (Hscan Hpnz d ltac:(lia)); contradiction
        | destruct Hd_div_x as [q Hx_eq];
          assert (2 <= q) by nia;
          assert (q < j);
          [ assert (q <= x ÷ j);
            [ apply Z.quot_le_lower_bound; try lia; nia
            | lia ]
          | assert (x mod q = 0);
            [ apply Znumtheory.Zdivide_mod; exists d; nia
            | specialize (Hscan Hpnz q ltac:(lia)); contradiction ] ] ]
    end.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | H : largest_prime_prefix i lv largest |- _ =>
        unfold largest_prime_prefix in H;
        destruct H as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] Hcase]]
    end.
    unfold largest_prime_prefix.
    repeat split; try lia.
    right.
    split.
    + exact Hprime_x.
    + split.
      * exists i. split; [lia | assumption].
      * intros k Hk Hk_prime.
      assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
        -- destruct Hcase as [[Hlargest_zero Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
           ++ exfalso. apply (Hnone k); lia || assumption.
           ++ assert (Znth k lv 0 <= largest) by (apply Hmax; lia || assumption).
              lia.
        -- subst k. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Proof.
  pre_process.
  unfold prime_scan_state in *.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  assert (Hnotprime_x : ~ Znumtheory.prime x).
  {
    intros Hprime_x.
    match goal with
    | Hzero : prime = 0 -> exists d : Z, 2 <= d < j /\ d < x /\ x mod d = 0,
      Hpe : prime = 0 |- _ =>
        destruct (Hzero Hpe) as [d [Hd_range [Hd_lt_x Hd_mod]]]
    end.
    assert (Hd_div_x : (d | x)) by (apply Znumtheory.Zmod_divide; lia).
    pose proof (Znumtheory.prime_divisors x Hprime_x d Hd_div_x) as Hd_cases.
    destruct Hd_cases as [Hd_eq | [Hd_eq | [Hd_eq | Hd_eq]]]; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | H : largest_prime_prefix i lv largest |- _ =>
        unfold largest_prime_prefix in H;
        destruct H as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] Hcase]]
    end.
    unfold largest_prime_prefix.
    repeat split; try lia.
    destruct Hcase as [[Hlargest_zero Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
    + left.
      split; [assumption |].
      intros k Hk.
      assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
      * apply Hnone; lia.
      * subst k.
        match goal with
        | Hx : x = Znth i lv 0 |- _ =>
            rewrite <- Hx; exact Hnotprime_x
        end.
    + right.
      split.
      * exact Hlargest_prime.
      * split.
        -- exists k0. split; [lia | exact Hk0_eq].
        -- intros k Hk Hk_prime.
        assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
           ++ apply Hmax; lia || assumption.
           ++ subst k.
              exfalso.
              match goal with
              | Hx : x = Znth i lv 0 |- _ => rewrite <- Hx in Hk_prime
              end.
              exact (Hnotprime_x Hk_prime).
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_3 : p094_skjkasdkd_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | H : largest_prime_prefix i lv largest |- _ =>
        unfold largest_prime_prefix in H;
        destruct H as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] Hcase]]
    end.
    unfold largest_prime_prefix.
    repeat split; try lia.
    destruct Hcase as [[Hlargest_zero Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
    + left.
      split; [assumption |].
      intros k Hk.
      assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
      * apply Hnone; lia.
      * subst k.
        intros Hprime_i.
        pose proof (Znumtheory.prime_ge_2 _ Hprime_i).
        lia.
    + right.
      split.
      * exact Hlargest_prime.
      * split.
        -- exists k0. split; [lia | exact Hk0_eq].
        -- intros k Hk Hk_prime.
        assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
           ++ apply Hmax; lia || assumption.
           ++ subst k. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_4_4 : p094_skjkasdkd_entail_wit_4_4.
Proof.
  pre_process.
  assert (Hnotprime_i : ~ Znumtheory.prime (Znth i lv 0)).
  {
    intros Hprime_i.
    pose proof (Znumtheory.prime_ge_2 _ Hprime_i).
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | H : largest_prime_prefix i lv largest |- _ =>
        unfold largest_prime_prefix in H;
        destruct H as [[Hi_lo Hi_hi] [[Hlargest_lo Hlargest_hi] Hcase]]
    end.
    unfold largest_prime_prefix.
    repeat split; try lia.
    destruct Hcase as [[Hlargest_zero Hnone] | [Hlargest_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
    + left.
      split; [assumption |].
      intros k Hk.
      assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
      * apply Hnone; lia.
      * subst k. exact Hnotprime_i.
    + right.
      split.
      * exact Hlargest_prime.
      * split.
        -- exists k0. split; [lia | exact Hk0_eq].
        -- intros k Hk Hk_prime.
        assert (k < i \/ k = i) as [Hk_lt | Hk_eq] by lia.
           ++ apply Hmax; lia || assumption.
           ++ subst k.
              exfalso.
              exact (Hnotprime_i Hk_prime).
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_6 : p094_skjkasdkd_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace i with lst_size_pre in * by lia.
    assumption.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_7 : p094_skjkasdkd_entail_wit_7.
Proof.
  pre_process.
  assert (Hdigit_bound :
            forall fuel digits n,
              0 <= n < 10 ^ Z.of_nat digits ->
              sum_digits_fuel n fuel <= 9 * Z.of_nat digits).
  {
    induction fuel as [|fuel IH]; intros digits n Hrange.
    - simpl.
      clear Hrange n.
      destruct (Z.of_nat digits) eqn:Hdigits; simpl; try lia.
    - destruct digits as [|digits].
      + simpl in Hrange.
        change (10 ^ 0) with 1 in Hrange.
        simpl.
        destruct (Z.leb_spec n 0); lia.
      + simpl.
        destruct (Z.leb_spec n 0); try lia.
        assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
        assert (Hdiv_range : 0 <= n / 10 < 10 ^ Z.of_nat digits).
        {
          split.
          - apply Z.div_pos; lia.
          - apply Z.div_lt_upper_bound; try lia.
            replace (10 * 10 ^ Z.of_nat digits) with (10 ^ Z.of_nat (S digits)).
            + lia.
            + rewrite Nat2Z.inj_succ.
              rewrite Z.pow_succ_r; lia.
        }
        specialize (IH digits (n / 10) Hdiv_range).
        pose proof (Nat2Z.inj_succ digits).
        nia.
  }
  match goal with
  | H : largest_prime_prefix lst_size_pre lv largest |- _ =>
      pose proof H as Hprefix_info;
      unfold largest_prime_prefix in Hprefix_info;
      destruct Hprefix_info as [[Hidx_lo Hidx_hi] [[Hlargest_lo Hlargest_hi] Hprefix_case]]
  end.
  Exists largest.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold digit_sum_state.
      split; [lia |].
      exists (Z.to_nat largest).
      repeat split.
      * lia.
      * lia.
      * destruct (Z.eq_dec largest 0) as [Hzero | Hnonzero].
        -- subst largest. simpl. lia.
        -- rewrite Z2Nat.id by lia.
           apply Z.pow_gt_lin_r; lia.
      * assert (0 <= largest < 10 ^ Z.of_nat 10%nat).
        {
          change (Z.of_nat 10%nat) with 10.
          change (10 ^ 10) with 10000000000.
          lia.
        }
        pose proof (Hdigit_bound (Z.to_nat largest) 10%nat largest ltac:(assumption)).
        change (Z.of_nat 10%nat) with 10 in H.
        lia.
    + unfold digit_sum_int_range.
      lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_8 : p094_skjkasdkd_entail_wit_8.
Proof.
  pre_process.
  unfold digit_sum_state in *.
  unfold digit_sum_int_range in *.
  match goal with
  | H : 0 <= original_2 <= INT_MAX /\ exists fuel : nat, _ |- _ =>
      destruct H as [Horig_range [fuel [Hcurrent_nonneg [Hsum_nonneg [Hcurrent_pow [Hdigits_bound Hdigits_eq]]]]]]
  end.
  destruct fuel as [|fuel].
  - simpl in Hcurrent_pow. lia.
  - assert (Hquotdiv : largest ÷ 10 = largest / 10) by (apply Z.quot_div_nonneg; lia).
    assert (Hremmod : Z.rem largest 10 = largest mod 10) by (apply Z.rem_mod_nonneg; lia).
    simpl in Hdigits_bound, Hdigits_eq.
    destruct (Z.leb_spec largest 0); try lia.
    Exists original_2.
    split_pure_spatial.
    + cancel (IntArray.full lst_pre lst_size_pre lv).
    + split_pures; dump_pre_spatial; try lia; try assumption.
      * unfold digit_sum_state.
        split; [lia |].
        exists fuel.
        repeat split.
        -- rewrite Hquotdiv. apply Z.div_pos; lia.
        -- rewrite Hremmod.
           assert (0 <= largest mod 10 < 10) by (apply Z.mod_pos_bound; lia).
           lia.
        -- rewrite Hquotdiv.
           apply Z.div_lt_upper_bound; try lia.
           replace (10 * 10 ^ Z.of_nat fuel) with (10 ^ Z.of_nat (S fuel)).
           ++ lia.
           ++ rewrite Nat2Z.inj_succ.
              rewrite Z.pow_succ_r; lia.
        -- rewrite Hquotdiv, Hremmod.
           lia.
        -- rewrite Hquotdiv, Hremmod.
           lia.
      * unfold digit_sum_int_range.
        rewrite Hquotdiv.
        split.
        -- apply Z.div_pos; lia.
        -- apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Proof.
  pre_process.
  assert (HIn_Znth :
            forall (l : list Z) (x : Z),
              In x l -> exists k, 0 <= k < Zlength l /\ x = Znth k l 0).
  {
    induction l as [|a l IH]; intros x Hin; simpl in Hin.
    - contradiction.
    - destruct Hin as [Hx | Hin].
      + subst x.
        exists 0.
        rewrite Zlength_cons.
        split; [pose proof (Zlength_nonneg l); lia | reflexivity].
      + destruct (IH x Hin) as [k [Hk_range Hk_eq]].
        exists (k + 1).
        rewrite Zlength_cons.
        split; [pose proof (Zlength_nonneg l); lia |].
        rewrite Znth_cons by lia.
        replace (k + 1 - 1) with k by lia.
        exact Hk_eq.
  }
  assert (HZnth_In :
            forall (l : list Z) (k d : Z),
              0 <= k < Zlength l -> In (Znth k l d) l).
  {
    induction l as [|a l IH]; intros k d Hk.
    - rewrite Zlength_correct in Hk. simpl in Hk. lia.
    - rewrite Zlength_cons in Hk.
      destruct (Z.eq_dec k 0) as [Hk0 | Hk0].
      + subst k. simpl. left. reflexivity.
      + simpl. right.
        rewrite Znth_cons by lia.
        apply IH.
        rewrite Zlength_correct in *.
        lia.
  }
  assert (Hdigit_rel :
            forall fuel n,
              0 <= n < 10 ^ Z.of_nat fuel ->
              digit_sum_rel n (sum_digits_fuel n fuel)).
  {
    induction fuel as [|fuel IH]; intros n Hrange.
    - simpl.
      assert (n = 0) by lia.
      subst n.
      constructor.
      lia.
    - simpl.
      destruct (Z.leb_spec n 0).
      + constructor. lia.
      + apply digit_sum_rel_step.
        * lia.
        * apply IH.
          split.
          -- apply Z.div_pos; lia.
          -- apply Z.div_lt_upper_bound; try lia.
             replace (10 * 10 ^ Z.of_nat fuel) with (10 ^ Z.of_nat (S fuel)).
             ++ lia.
             ++ rewrite Nat2Z.inj_succ.
                rewrite Z.pow_succ_r; lia.
  }
  unfold digit_sum_state in *.
  unfold digit_sum_int_range in *.
  match goal with
  | H : 0 <= original <= INT_MAX /\ exists fuel : nat, _ |- _ =>
      destruct H as [Horig_range [fuel [Hcurrent_nonneg [Hsum_nonneg [Hcurrent_pow [Hdigits_bound Hdigits_eq]]]]]]
  end.
  assert (largest = 0) by lia.
  subst largest.
  assert (Hzero_digits : sum_digits_fuel 0 fuel = 0)
    by (destruct fuel; reflexivity).
  assert (Hsum_eq_final : sum = sum_digits_fuel original (Z.to_nat original)).
  {
    rewrite Hzero_digits in Hdigits_eq.
    lia.
  }
  assert (Horig_pow : 0 <= original < 10 ^ Z.of_nat (Z.to_nat original)).
  {
    split; [lia |].
    destruct (Z.eq_dec original 0) as [Horig0 | Horig_nonzero].
    - subst original. simpl. lia.
    - rewrite Z2Nat.id by lia.
      apply Z.pow_gt_lin_r; lia.
  }
  pose proof (Hdigit_rel (Z.to_nat original) original Horig_pow) as Hdigit_sum_rel.
  rewrite <- Hsum_eq_final in Hdigit_sum_rel.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_94_spec.
    match goal with
    | H : largest_prime_prefix lst_size_pre lv original |- _ =>
        unfold largest_prime_prefix in H;
        destruct H as [[Hidx_lo Hidx_hi] [[Horiginal_lo Horiginal_hi] Hprefix_case]]
    end.
    destruct Hprefix_case as [[Horiginal_zero Hno_prime] | [Horiginal_prime [[k0 [Hk0_range Hk0_eq]] Hmax]]].
    + right.
      split.
      * intros x Hin.
        destruct (HIn_Znth lv x Hin) as [k [Hk_range Hx_eq]].
        rewrite Hx_eq.
        apply Hno_prime.
        lia.
      * subst original.
        simpl in Hsum_eq_final.
        lia.
    + left.
      exists original.
      split.
      * rewrite Hk0_eq.
        apply HZnth_In.
        lia.
      * split.
        -- exact Horiginal_prime.
        -- split.
           ++ intros p' Hp'_in Hp'_prime.
              destruct (HIn_Znth lv p' Hp'_in) as [k [Hk_range Hp'_eq]].
              rewrite Hp'_eq.
              apply Hmax.
              ** lia.
              ** rewrite <- Hp'_eq.
                 exact Hp'_prime.
           ++ exact Hdigit_sum_rel.
Qed.
