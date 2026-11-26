Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p094_skjkasdkd.
Import naive_C_Rules.
Local Open Scope Z_scope.

(* Avoid separation-logic redefinitions of left/right in this file. *)
Local Ltac lor_left := apply or_introl.
Local Ltac lor_right := apply or_intror.

Lemma divide_abs_le : forall a b : Z, b <> 0 -> (a | b) -> Z.abs a <= Z.abs b.
Proof.
  intros a b Hb0 Hd.
  destruct Hd as [k Hk].
  assert (Hkpos : 0 <= Z.abs k) by apply Z.abs_nonneg.
  assert (Hk1 : 1 <= Z.abs k).
  { destruct (Z.eq_dec (Z.abs k) 0) as [Hk0 | Hk0].
    - assert (k = 0).
      { destruct (Zabs_spec k) as [[Hkn Hke] | [Hkn Hke]]; lia. }
      subst k. rewrite Z.mul_0_l in Hk. contradiction.
    - lia. }
  rewrite Hk. rewrite Z.abs_mul. nia.
Qed.

Lemma div_lt_upper_bound_converse : forall a b q : Z, 0 < b -> a / b < q -> a < b * q.
Proof.
  intros a b q Hb H.
  apply Z.lt_le_pred in H.
  apply Z.lt_le_trans with (b * Z.succ (a / b)); [apply Z.mul_succ_div_gt; lia | ].
  apply Z.mul_le_mono_nonneg_l; lia.
Qed.

(* Helper: if prime_scan_state holds with prime <> 0 and j > x/j, then x is prime. *)
Lemma prime_from_prime_scan_state :
  forall x j prime_flag,
    prime_scan_state x j prime_flag ->
    prime_flag <> 0 ->
    j > x / j ->
    prime x.
Proof.
  intros x j prime_flag Hps Hpne Hj.
  unfold prime_scan_state in Hps.
  destruct Hps as [Hx [Hjrange [Hprange [Hnofactor _]]]].
  apply Znumtheory.prime_intro.
  - lia.
  - intros d Hd.
    destruct Hd as [Hd1 Hdx].
    apply Znumtheory.Zis_gcd_intro.
    + apply Z.divide_1_l.
    + apply Z.divide_1_l.
    + intros g Hgd Hgx.
      destruct (Z.eq_dec g 1) as [Hg1 | Hg1].
      { subst. apply Z.divide_1_l. }
      destruct (Z.eq_dec g (-1)) as [Hg1' | Hg1'].
      { subst. exists (-1). lia. }
      exfalso.
      assert (Hg0 : g <> 0).
      { intro H. subst g. destruct Hgx as [k Hk]. nia. }
      assert (Hgabs : 2 <= Z.abs g).
      { destruct (Z_le_gt_dec 0 g).
        - rewrite Z.abs_eq; lia.
        - rewrite Z.abs_neq; lia. }
      assert (Hgxabs : (Z.abs g | x)).
      { destruct Hgx as [k Hk].
        destruct (Z_le_gt_dec 0 g).
        - exists k. rewrite Hk. rewrite Z.abs_eq; lia.
        - exists (-k). rewrite Hk. rewrite Z.abs_neq; lia. }
      assert (Hgltj : Z.abs g >= j).
      { destruct (Z_lt_ge_dec (Z.abs g) j) as [Hlt | Hge]; [ | lia].
        specialize (Hnofactor Hpne (Z.abs g) ltac:(lia)).
        contradict Hnofactor.
        replace (x mod (Z.abs g)) with 0; [reflexivity | ].
        symmetry. apply Z.mod_divide; [lia | exact Hgxabs]. }
      destruct Hgxabs as [q Hq].
      assert (Hqltj : q < j).
      { assert (Hqq : q = x / Z.abs g).
        { apply Z.div_unique with (r := 0).
          - lia.
          - rewrite Hq. lia. }
        rewrite Hqq.
        apply Z.le_lt_trans with (x / j).
        - apply Z.div_le_compat_l; lia.
        - lia. }
      assert (Hq2 : 2 <= q).
      { assert (Hgltx : Z.abs g < x).
        { assert (Hgdabs : (Z.abs g | d)).
          { destruct Hgd as [k Hk].
            destruct (Z_le_gt_dec 0 g).
            - exists k. rewrite Hk. rewrite Z.abs_eq; lia.
            - exists (-k). rewrite Hk. rewrite Z.abs_neq; lia. }
          apply divide_abs_le in Hgdabs; [|lia].
          destruct (Zabs_spec d) as [[Hdpos _] | [_ Hdneg]]; lia. }
        nia. }
      specialize (Hnofactor Hpne q ltac:(lia)).
      contradict Hnofactor.
      replace (x mod q) with 0.
      * reflexivity.
      * symmetry. apply Z.mod_divide; [lia | exists (Z.abs g); nia].
Qed.

Lemma sum_digits_fuel_nonneg : forall n fuel, 0 <= sum_digits_fuel n fuel.
Proof.
  intros n fuel. generalize dependent n. induction fuel; intros n; simpl; [lia | ].
  destruct (Z.leb n 0); [lia | ].
  apply Z.add_nonneg_nonneg.
  - apply Z.mod_pos_bound; lia.
  - apply IHfuel.
Qed.

(* Helper: remaining digit sum is at least the last digit. *)
Lemma sum_digits_fuel_ge_last_digit :
  forall n fuel,
    0 < n ->
    (0 < fuel)%nat ->
    n mod 10 <= sum_digits_fuel n fuel.
Proof.
  intros n fuel Hn Hfuel.
  destruct fuel; [inversion Hfuel |].
  simpl.
  destruct (Z.leb_spec n 0); [lia |].
  rewrite <- (Z.add_0_r (n mod 10)).
  apply Z.add_le_mono; [lia | apply sum_digits_fuel_nonneg].
Qed.

(* Helper: digit_sum_state holds at loop entry (n, n, 0). *)
Lemma digit_sum_state_init :
  forall n,
    0 <= n <= INT_MAX ->
    digit_sum_state n n 0.
Proof. Admitted.

(* Helper: digit_sum_state preserved by one loop iteration. *)
Lemma digit_sum_state_step :
  forall original n sum,
    digit_sum_state original n sum ->
    n > 0 ->
    digit_sum_state original (n / 10) (sum + n mod 10).
Proof. Admitted.

(* Helper: at loop exit, digit_sum_state implies digit_sum_rel. *)
Lemma digit_sum_state_final :
  forall original sum,
    digit_sum_state original 0 sum ->
    digit_sum_rel original sum.
Proof. Admitted.
