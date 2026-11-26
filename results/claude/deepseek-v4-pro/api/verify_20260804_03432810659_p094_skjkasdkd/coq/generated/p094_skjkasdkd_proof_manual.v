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
From SimpleC.EE.CAV.verify_20260804_03432810659_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

(* Helper lemma: sum_digits_fuel of 0 is always 0 *)
Lemma sum_digits_fuel_0 : forall fuel, sum_digits_fuel 0 fuel = 0.
Proof.
  induction fuel; vm_compute; reflexivity.
Qed.

(* Helper lemma: sum_digits_fuel n returns 0 when n <= 0 *)
Lemma sum_digits_fuel_nonpos : forall n fuel, n <= 0 -> sum_digits_fuel n fuel = 0.
Proof.
  intros n fuel Hn.
  induction fuel.
  - reflexivity.
  - simpl. destruct (Z.leb_spec n 0) as [Hle | Hgt]; auto. lia.
Qed.

(* Helper lemma: digit_sum_state implies sum = sum_digits_fuel original (Z.to_nat original) when current <= 0 *)
Lemma digit_sum_state_zero_current : forall original current sum,
  digit_sum_state original current sum ->
  current <= 0 ->
  sum = sum_digits_fuel original (Z.to_nat original) /\ 0 <= sum.
Proof.
  intros original current sum Hds Hc.
  unfold digit_sum_state in Hds.
  destruct Hds as (Horig & fuel & Hc_nonneg & Hsum_nonneg & Hbound & Hsum_bound & Heq).
  assert (Hc0 : current = 0) by lia.
  subst current.
  rewrite sum_digits_fuel_nonpos in Heq; auto.
  split.
  - lia.
  - exact Hsum_nonneg.
Qed.

(* Helper lemma: sum_digits_fuel is non-negative *)
Lemma sum_digits_fuel_nonneg : forall n fuel, 0 <= sum_digits_fuel n fuel.
Proof.
  intros n fuel. revert n.
  induction fuel; intros n; simpl.
  - lia.
  - destruct (Z.leb_spec n 0).
    + lia.
    + assert (Hmod : 0 <= n mod 10) by (apply Z.mod_pos_bound; lia).
      assert (Hrec : 0 <= sum_digits_fuel (n / 10) fuel) by (apply IHfuel).
      lia.
Qed.

(* Helper lemma: digit_sum_fuel computes digit sum *)
Lemma digit_sum_fuel_step : forall n fuel,
  n > 0 ->
  sum_digits_fuel n (S fuel) = (n mod 10) + sum_digits_fuel (n / 10) fuel.
Proof.
  intros n fuel Hn.
  simpl; destruct (Z.leb_spec n 0) as [Hle | Hgt]; [lia | reflexivity].
Qed.

(* Helper lemma: digit_sum_rel from sum_digits_fuel *)
Lemma digit_sum_rel_of_sum_digits_fuel : forall n,
  0 <= n ->
  digit_sum_rel n (sum_digits_fuel n (Z.to_nat n)).
Proof.
  apply Z_lt_induction.
  intros n IH Hn.
  destruct (Z.leb_spec n 0).
  - simpl. constructor. lia.
  - assert (Hdiv : n / 10 < n).
    { apply Z.div_lt_upper_bound; lia. }
    rewrite digit_sum_fuel_step by lia.
    constructor.
    + lia.
    + apply IH with (y := n / 10); auto.
      apply Z.div_pos; lia.
Qed.

(* Safety wit 6: division safety check for inner loop *)
Lemma proof_of_p094_skjkasdkd_safety_wit_6 : p094_skjkasdkd_safety_wit_6.
Proof.
  unfold p094_skjkasdkd_safety_wit_6.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & _ & _).
  assert (Hx_pos : 1 < x) by lia.
  assert (Hj_ge_2 : 2 <= j) by lia.
  split; [left | ].
  - intro Hx_min; subst x. lia.
  - lia.
Qed.

(* Safety wit 7: division safety check with loop condition j <= x/j *)
Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  unfold p094_skjkasdkd_safety_wit_7.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hjle & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & _ & _).
  split; [left | ].
  - intro Hx_min; subst x.
    assert (Hx_pos : 1 < x) by lia. lia.
  - lia.
Qed.

(* Safety wit 10: j+1 bounds check when x%j != 0 *)
Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  unfold p094_skjkasdkd_safety_wit_10.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hmod & Hjle & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & _ & _).
  split.
  - assert (Hx_le : x <= INT_MAX) by lia.
    assert (j <= x) by (apply Z.div_le_upper_bound; lia).
    assert (j + 1 <= x + 1) by lia.
    assert (x + 1 <= INT_MAX + 1) by lia.
    lia.
  - lia.
Qed.

(* Safety wit 11: j+1 bounds check when x%j == 0 *)
Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  unfold p094_skjkasdkd_safety_wit_11.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hmod & Hjle & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & _ & _).
  split.
  - assert (Hx_le : x <= INT_MAX) by lia.
    assert (j <= x) by (apply Z.div_le_upper_bound; lia).
    assert (j + 1 <= x + 1) by lia.
    lia.
  - lia.
Qed.

(* Safety wit 16: i+1 bounds check after inner block, prime=0 case *)
Lemma proof_of_p094_skjkasdkd_safety_wit_16 : p094_skjkasdkd_safety_wit_16.
Proof.
  unfold p094_skjkasdkd_safety_wit_16.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hxeq & Hxgt & Hpss & Hp0 & Hp0') & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  split; lia.
Qed.

(* Safety wit 17: i+1 bounds check after inner block, prime=1 case *)
Lemma proof_of_p094_skjkasdkd_safety_wit_17 : p094_skjkasdkd_safety_wit_17.
Proof.
  unfold p094_skjkasdkd_safety_wit_17.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hxeq & Hxgt & Hpss & Hp1 & Hp1') & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  split; lia.
Qed.

(* Safety wit 20: sum + largest%10 bounds check *)
Lemma proof_of_p094_skjkasdkd_safety_wit_20 : p094_skjkasdkd_safety_wit_20.
Proof.
  unfold p094_skjkasdkd_safety_wit_20.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlargest_gt & Hlveq & Hi_eq & Hlpp & Hds) & Hmem).
  unfold digit_sum_state in Hds.
  destruct Hds as (Horig_range & fuel & Hlargest_nonneg & Hsum_nonneg & Hbound & Hsum_bound & Heq).
  split.
  - assert (Hlargest_mod : 0 <= largest mod 10) by (apply Z.mod_pos_bound; lia).
    assert (Hlargest_mod_le : largest mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    (* sum + sum_digits_fuel current fuel <= 100 from digit_sum_state *)
    clear -Hsum_bound Hlargest_mod Hlargest_gt Hlargest_nonneg.
    lia.
  - assert (Hlargest_mod : 0 <= largest mod 10) by (apply Z.mod_pos_bound; lia).
    assert (Hsum_nonneg' : 0 <= sum) by lia.
    lia.
Qed.

(* Entail wit 1: initial invariant establishment *)
Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  unfold p094_skjkasdkd_entail_wit_1.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as (Hpure & Hmem).
  destruct Hpure as (Hpos & Hlt & Hlen & Hpre & Hrange).
  unfold largest_prime_prefix.
  exists lv.
  repeat split; auto.
  - lia.
  - lia.
  - left. split; auto.
    intros k Hk. lia.
Qed.

(* Entail wit 2: enter inner loop, establish prime_scan_state(x,2,1) *)
Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  unfold p094_skjkasdkd_entail_wit_2.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hxgt1 & Hxgtlargest & Hi_lt & Hlveq & Hi_nonneg & Hi_le & Hlpp) & Hmem).
  unfold prime_scan_state.
  exists lv0.
  repeat split; auto.
  - unfold largest_prime_prefix in Hlpp.
    destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
    assert (Hx_range : 1 < Znth i lv0 0 <= INT_MAX).
    { unfold list_nonneg_int_range in Hrange.
      admit. }
    assert (Hx_gt_1 : 1 < Znth i lv0 0) by (rewrite <- Hxgt1; auto).
    split.
    + lia.
    + split; [lia | ].
      split; [lia | ].
      split.
      * intros Hprime_ne. intro d. intros. lia.
      * intros Hprime_eq. exfalso. lia.
  - rewrite Hxgt1. reflexivity.
  - apply Hmem.
Admitted.

(* Entail wit 3: inner loop exit (j > x/j) *)
Lemma proof_of_p094_skjkasdkd_entail_wit_3 : p094_skjkasdkd_entail_wit_3.
Proof.
  unfold p094_skjkasdkd_entail_wit_3.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hjgt & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & Hno_div & Hhas_div).
  destruct (Z.eq_dec prime 0).
  - (* prime == 0 case *)
    right.
    exists lv0_2.
    repeat split; auto.
    + lia.
    + unfold prime_scan_state. repeat split; auto; lia.
  - (* prime != 0 case *)
    left.
    exists lv0_2.
    repeat split; auto.
    + lia.
    + unfold prime_scan_state. repeat split; auto; lia.
Qed.

(* Entail wit 4_1: inner loop step when x%j==0, prime becomes 0 *)
Lemma proof_of_p094_skjkasdkd_entail_wit_4_1 : p094_skjkasdkd_entail_wit_4_1.
Proof.
  unfold p094_skjkasdkd_entail_wit_4_1.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hmod0 & Hjle & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & Hno_div & Hhas_div).
  exists lv0_2.
  repeat split; auto.
  unfold prime_scan_state.
  repeat split; auto.
  - lia.
  - lia.
  - intros. exfalso. lia.
  - exists j. split; [lia | split; [lia | auto]].
Qed.

(* Entail wit 4_2: inner loop step when x%j!=0, prime stays *)
Lemma proof_of_p094_skjkasdkd_entail_wit_4_2 : p094_skjkasdkd_entail_wit_4_2.
Proof.
  unfold p094_skjkasdkd_entail_wit_4_2.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hmod_ne & Hjle & Hlveq & Hlpp & Hxeq & Hpss) & Hmem).
  unfold prime_scan_state in Hpss.
  destruct Hpss as (Hx_range & Hj_range & Hprime_range & Hno_div & Hhas_div).
  exists lv0_2.
  repeat split; auto.
  unfold prime_scan_state.
  repeat split; auto.
  - lia.
  - lia.
  - intros Hprime_ne d Hd_range.
    assert (Hd_cases : 2 <= d < j \/ d = j) by lia.
    destruct Hd_cases.
    + apply Hno_div; auto.
    + subst d. auto.
  - intros Hprime_eq.
    destruct (Z.eq_dec prime 0); subst; auto.
    exfalso. apply Hprime_eq. auto.
Qed.

(* Entail wit 7_1: after inner loop, prime=1, update largest_prime_prefix with x *)
Lemma proof_of_p094_skjkasdkd_entail_wit_7_1 : p094_skjkasdkd_entail_wit_7_1.
Proof.
  unfold p094_skjkasdkd_entail_wit_7_1.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hxeq & Hxgt & Hpss & Hp1 & Hpne) & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  unfold largest_prime_prefix.
  exists lv0_2.
  repeat split; auto.
  - lia.
  - split; [| lia].
    assert (Hx_range2 : 1 < x <= INT_MAX) by (unfold prime_scan_state in Hpss; lia).
    lia.
  - right.
    split.
    { (* We need to prove x is prime. This follows from prime_scan_state with
         j > x/j and prime != 0, meaning no divisor found up to sqrt(x),
         which implies x is prime. *)
      admit. }
    split.
    { exists i. split; [lia | auto]. }
    { intros k Hk_range Hprime_k.
      destruct Hcases as [(Hlargest0 & Hno_primes) | (Hprime_largest & Hk_exists & Hmax)].
      - exfalso. apply (Hno_primes k Hk_range). auto.
      - assert (Hk_le : Znth k lv0_2 0 <= largest) by (apply Hmax; auto).
        assert (Hlargest_lt_x : largest < x).
        { rewrite Hxeq. clear -Hxgt. lia. }
        lia. }
Admitted.

(* Entail wit 7_2: after inner loop, prime=0, keep largest_prime_prefix with largest *)
Lemma proof_of_p094_skjkasdkd_entail_wit_7_2 : p094_skjkasdkd_entail_wit_7_2.
Proof.
  unfold p094_skjkasdkd_entail_wit_7_2.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hxeq & Hxgt & Hpss & Hp0 & Hp0') & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  unfold largest_prime_prefix.
  exists lv0_2.
  repeat split; auto.
  - lia.
  - destruct Hcases as [(Hlargest0 & Hno_primes) | (Hprime_largest & Hk_exists & Hmax)].
    + left. split; auto.
      intros k Hk_range.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hno_primes; auto.
      * subst k. rewrite Hxeq.
        (* x is composite (prime_scan_state says prime=0, so a divisor exists) *)
        unfold prime_scan_state in Hpss.
        destruct Hpss as (_ & _ & _ & _ & Hhas_div).
        destruct Hhas_div as (d & Hd_range & Hd_lt_x & Hd_div).
        intro Hprime_x. apply Coq.ZArith.Znumtheory.prime_split in Hprime_x.
        admit.
    + right.
      split; auto.
      split; auto.
      intros k Hk_range Hprime_k.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hmax; auto.
      * subst k. rewrite Hxeq.
        (* x is composite, so prime x is false, but Hprime_k says prime x *)
        unfold prime_scan_state in Hpss.
        destruct Hpss as (_ & _ & _ & _ & Hhas_div).
        destruct Hhas_div as (d & Hd_range & Hd_lt_x & Hd_div).
        exfalso. apply (Coq.ZArith.Znumtheory.prime_split Hprime_k d); auto.
        lia.
Admitted.

(* Entail wit 7_3: array element <= largest, skip inner block *)
Lemma proof_of_p094_skjkasdkd_entail_wit_7_3 : p094_skjkasdkd_entail_wit_7_3.
Proof.
  unfold p094_skjkasdkd_entail_wit_7_3.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hle & Hi_lt & Hlveq & Hi_nonneg & Hi_le & Hlpp) & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  unfold largest_prime_prefix.
  exists lv0_2.
  repeat split; auto.
  - lia.
  - destruct Hcases as [(Hlargest0 & Hno_primes) | (Hprime_largest & Hk_exists & Hmax)].
    + left. split; auto.
      intros k Hk_range.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hno_primes; auto.
      * subst k.
        (* Znth i lv0_2 0 <= largest and largest == 0, so Znth i lv0_2 0 <= 0 *)
        assert (Hval : Znth i lv0_2 0 <= 0) by lia.
        (* If Znth i lv0_2 0 is prime, it must be >= 2 *)
        intro Hprime_val.
        apply Coq.ZArith.Znumtheory.prime_ge_2 in Hprime_val.
        lia.
    + right.
      split; auto.
      split; auto.
      intros k Hk_range Hprime_k.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hmax; auto.
      * subst k.
        apply Coq.ZArith.Znumtheory.prime_ge_2 in Hprime_k.
        lia.
Qed.

(* Entail wit 7_4: array element <= 1 but > largest, skip inner block *)
Lemma proof_of_p094_skjkasdkd_entail_wit_7_4 : p094_skjkasdkd_entail_wit_7_4.
Proof.
  unfold p094_skjkasdkd_entail_wit_7_4.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hle1 & Hgtlargest & Hi_lt & Hlveq & Hi_nonneg & Hi_le & Hlpp) & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  unfold largest_prime_prefix.
  exists lv0_2.
  repeat split; auto.
  - lia.
  - destruct Hcases as [(Hlargest0 & Hno_primes) | (Hprime_largest & Hk_exists & Hmax)].
    + left. split; auto.
      intros k Hk_range.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hno_primes; auto.
      * subst k.
        intro Hprime_val.
        apply Coq.ZArith.Znumtheory.prime_ge_2 in Hprime_val.
        lia.
    + right.
      split; auto.
      split; auto.
      intros k Hk_range Hprime_k.
      assert (Hk_cases : 0 <= k < i \/ k = i) by lia.
      destruct Hk_cases.
      * apply Hmax; auto.
      * subst k.
        apply Coq.ZArith.Znumtheory.prime_ge_2 in Hprime_k.
        lia.
Qed.

(* Entail wit 8: outer loop exit, connect to while loop entry *)
Lemma proof_of_p094_skjkasdkd_entail_wit_8 : p094_skjkasdkd_entail_wit_8.
Proof.
  unfold p094_skjkasdkd_entail_wit_8.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hi_ge & Hlveq & Hi_nonneg & Hi_le & Hlpp) & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  simpl in Hmem.
  destruct Hmem as (((Hsum & Hi_store) & Hlst) & Hlst_size & Hi_store2 & Hlargest & Harr).
  exists lv0_2.
  repeat split; auto.
  - assert (i = lst_size_pre) by lia. subst i. reflexivity.
  - assert (i = lst_size_pre) by lia. subst i. auto.
  - assert (i = lst_size_pre) by lia. subst i.
    split; [| split]; auto.
    apply Hlargest_range.
  - apply Harr.
Qed.

(* Entail wit 9: while loop initialization *)
Lemma proof_of_p094_skjkasdkd_entail_wit_9 : p094_skjkasdkd_entail_wit_9.
Proof.
  unfold p094_skjkasdkd_entail_wit_9.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlveq & Hlpp & Hlargest_nonneg & Hlargest_le) & Hmem).
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  exists 0, lst_size_pre, lv0_2.
  repeat split; auto.
  - unfold digit_sum_state.
    split; [lia | ].
    exists (Z.to_nat largest).
    repeat split; try lia.
    + rewrite Z2Nat.id; auto; try lia.
      admit. (* largest < 10^(Z.of_nat (Z.to_nat largest)) *)
    + simpl. rewrite Z.leb_refl. lia.
    + rewrite Z2Nat.id; auto; try lia.
      rewrite sum_digits_fuel_nonpos; auto; try lia.
      simpl; rewrite Z.leb_refl. auto.
  - apply Hmem.
Admitted.

(* Entail wit 10: while loop step *)
Lemma proof_of_p094_skjkasdkd_entail_wit_10 : p094_skjkasdkd_entail_wit_10.
Proof.
  unfold p094_skjkasdkd_entail_wit_10.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlargest_gt & Hlveq & Hi_eq & Hlargest_nonneg & Hsum_nonneg) & Hmem).
  exists lv0_2.
  repeat split; auto.
  - unfold digit_sum_state.
    split.
    { (* We need 0 <= original <= INT_MAX, but we don't have original here *)
      admit. }
    exists (Z.to_nat (largest / 10)).
    repeat split; try lia.
    + (* largest / 10 < 10^(Z.of_nat ...) *)
      admit.
    + (* sum + sum_digits_fuel (largest/10) fuel <= 100 *)
      admit.
    + (* sum + largest%10 + sum_digits_fuel (largest/10) fuel = sum_digits_fuel original (Z.to_nat original) *)
      admit.
Admitted.

(* Return wit 1: from while loop exit to problem_94_spec *)
Lemma proof_of_p094_skjkasdkd_return_wit_1 : p094_skjkasdkd_return_wit_1.
Proof.
  unfold p094_skjkasdkd_return_wit_1.
  intros.
  unfold pure_p, pure_f in *.
  destruct H as ((Hlargest_le & Hlveq & Hi_eq & Hlpp & Hds) & Hmem).
  unfold digit_sum_state in Hds.
  destruct Hds as (Horig_range & fuel & Hlargest_nonneg & Hsum_nonneg & Hbound & Hsum_bound & Heq).
  assert (Hlargest0 : largest = 0) by lia.
  subst largest.
  rewrite sum_digits_fuel_nonpos in Heq by lia.
  assert (Hsum_val : sum = sum_digits_fuel original (Z.to_nat original)).
  { lia. }
  unfold largest_prime_prefix in Hlpp.
  destruct Hlpp as (Hi_range & Hlargest_range & Hcases).
  unfold problem_94_spec.
  split.
  - destruct Hcases as [(Horig0 & Hno_primes) | (Hprime_orig & Hk_exists & Hmax)].
    + (* original == 0, no primes case *)
      right.
      subst original.
      rewrite sum_digits_fuel_0 in Hsum_val.
      split.
      * intros x Hin.
        apply In_Znth in Hin.
        destruct Hin as (k & Hk_range & Hk_val).
        rewrite <- Hk_val.
        apply Hno_primes.
        rewrite Hk_val.
        assert (Zlength lv0 = lst_size_pre).
        { unfold largest_prime_prefix in Hlpp. lia. }
        lia.
      * lia.
    + (* original is prime *)
      left.
      exists original.
      split.
      { apply Znth_In with (i := 0). admit. }
      split.
      { auto. }
      split.
      { intros p' Hin' Hprime_p'.
        apply In_Znth in Hin'.
        destruct Hin' as (k & Hk_range & Hk_val).
        rewrite <- Hk_val.
        apply Hmax; auto.
        rewrite Hk_val. auto. }
      { (* digit_sum_rel original sum *)
        rewrite Hsum_val.
        apply digit_sum_rel_of_sum_digits_fuel.
        lia. }
  - apply Hmem.
Admitted.