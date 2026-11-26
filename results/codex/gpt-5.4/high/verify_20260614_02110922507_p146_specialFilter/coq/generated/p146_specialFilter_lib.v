Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p146_specialFilter.

Import ListNotations.
Open Scope Z_scope.

Lemma odd_true_of_mod2_eq_1 :
  forall z, z mod 2 = 1 -> Z.odd z = true.
Proof.
  intros z Hmod.
  destruct (Z.odd z) eqn:Hodd; [reflexivity |].
  rewrite Zmod_odd in Hmod.
  rewrite Hodd in Hmod.
  discriminate.
Qed.

Lemma odd_false_of_mod2_neq_1 :
  forall z, z mod 2 <> 1 -> Z.odd z = false.
Proof.
  intros z Hmod.
  destruct (Z.odd z) eqn:Hodd; [| reflexivity].
  exfalso.
  apply Hmod.
  rewrite Zmod_odd.
  rewrite Hodd.
  reflexivity.
Qed.

Lemma msd_fuel_small :
  forall fuel n, 0 <= n < 10 -> msd_fuel fuel n = n.
Proof.
  intros fuel n Hrange.
  destruct fuel as [| fuel']; simpl.
  - apply Z.mod_small. lia.
  - destruct (Z_lt_dec n 10); lia.
Qed.

Lemma first_digit_state_init :
  forall x, 10 < x -> first_digit_state x x.
Proof.
  intros x Hx.
  unfold first_digit_state, first_digit_value.
  exists (Z.to_nat x).
  split.
  - lia.
  - split.
    + rewrite Z2Nat.id by lia.
      apply Z.pow_gt_lin_r; lia.
    + reflexivity.
Qed.

Lemma first_digit_state_step :
  forall original current,
    current >= 10 ->
    first_digit_state original current ->
    first_digit_state original (current / 10).
Proof.
  intros original current Hge Hstate.
  unfold first_digit_state in *.
  destruct Hstate as [fuel [[Hcur0 Hle_orig] [Hpow Heq]]].
  destruct fuel as [| fuel'].
  - simpl in Hpow. lia.
  - exists fuel'.
    split.
    + split.
      * apply Z.div_pos; lia.
      * assert (Hdiv_le : current / 10 <= current).
        { apply Z.div_le_upper_bound; lia. }
        lia.
    + split.
      * replace (10 ^ Z.of_nat (S fuel')) with (10 * 10 ^ Z.of_nat fuel') in Hpow.
        2: {
          rewrite Nat2Z.inj_succ.
          rewrite Z.pow_succ_r by lia.
          lia.
        }
        apply Z.div_lt_upper_bound; lia.
      * simpl in Heq.
        destruct (Z_lt_dec current 10); [lia | exact Heq].
Qed.

Lemma first_digit_state_done :
  forall original current,
    0 <= current < 10 ->
    first_digit_state original current ->
    first_digit_value original = current.
Proof.
  intros original current Hrange Hstate.
  unfold first_digit_state, first_digit_value in *.
  destruct Hstate as [fuel [_ [_ Heq]]].
  rewrite Heq.
  apply msd_fuel_small.
  exact Hrange.
Qed.

Lemma first_digit_state_nonneg :
  forall original current,
    first_digit_state original current ->
    0 <= current.
Proof.
  intros original current Hstate.
  unfold first_digit_state in Hstate.
  destruct Hstate as [fuel [[Hcur _] _]].
  lia.
Qed.

Lemma rem_eq_mod_nonneg :
  forall x y,
    0 <= x ->
    0 < y ->
    Z.rem x y = x mod y.
Proof.
  intros x y Hx Hy.
  pose proof (Zquot.Zquotrem_Zdiv_eucl_pos x y Hx Hy) as [_ Hrem].
  exact Hrem.
Qed.

Lemma special_number_true_from_state :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = x mod 10 ->
    0 <= last < 10 ->
    first mod 2 = 1 ->
    last mod 2 = 1 ->
    special_number_b x = true.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_odd Hlast_odd.
  unfold special_number_b, last_digit.
  assert (Hx_nonneg : 0 <= x) by lia.
  rewrite Z.abs_eq by lia.
  replace (10 <? x) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (first_digit_state_done x first Hfirst Hstate) as Hdone.
  unfold first_digit_value in Hdone.
  rewrite Hdone.
  replace (x mod 10) with last by lia.
  rewrite Z.abs_eq by lia.
  rewrite (odd_true_of_mod2_eq_1 first Hfirst_odd).
  rewrite (odd_true_of_mod2_eq_1 last Hlast_odd).
  reflexivity.
Qed.

Lemma special_number_true_from_state_rem :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = Z.rem x 10 ->
    0 <= last < 10 ->
    Z.rem first 2 = 1 ->
    Z.rem last 2 = 1 ->
    special_number_b x = true.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_odd Hlast_odd.
  assert (Hx_nonneg : 0 <= x) by lia.
  assert (Hfirst_nonneg : 0 <= first) by lia.
  assert (Hlast_nonneg : 0 <= last) by lia.
  rewrite (rem_eq_mod_nonneg x 10 Hx_nonneg ltac:(lia)) in Hlast.
  rewrite (rem_eq_mod_nonneg first 2 Hfirst_nonneg ltac:(lia)) in Hfirst_odd.
  rewrite (rem_eq_mod_nonneg last 2 Hlast_nonneg ltac:(lia)) in Hlast_odd.
  exact (special_number_true_from_state x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_odd Hlast_odd).
Qed.

Lemma special_number_false_from_small :
  forall x, x <= 10 -> special_number_b x = false.
Proof.
  intros x Hx.
  unfold special_number_b.
  replace (10 <? x) with false by (symmetry; apply Z.ltb_ge; lia).
  reflexivity.
Qed.

Lemma special_number_false_from_first :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = x mod 10 ->
    0 <= last < 10 ->
    first mod 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_even.
  unfold special_number_b, last_digit.
  assert (Hx_nonneg : 0 <= x) by lia.
  rewrite Z.abs_eq by lia.
  replace (10 <? x) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (first_digit_state_done x first Hfirst Hstate) as Hdone.
  unfold first_digit_value in Hdone.
  rewrite Hdone.
  replace (x mod 10) with last by lia.
  rewrite Z.abs_eq by lia.
  rewrite (odd_false_of_mod2_neq_1 first Hfirst_even).
  reflexivity.
Qed.

Lemma special_number_false_from_first_rem :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = Z.rem x 10 ->
    0 <= last < 10 ->
    Z.rem first 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_even.
  assert (Hx_nonneg : 0 <= x) by lia.
  assert (Hfirst_nonneg : 0 <= first) by lia.
  rewrite (rem_eq_mod_nonneg x 10 Hx_nonneg ltac:(lia)) in Hlast.
  rewrite (rem_eq_mod_nonneg first 2 Hfirst_nonneg ltac:(lia)) in Hfirst_even.
  exact (special_number_false_from_first x first last Hx Hfirst Hstate Hlast Hlast_range Hfirst_even).
Qed.

Lemma special_number_false_from_last :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = x mod 10 ->
    0 <= last < 10 ->
    last mod 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hlast_even.
  unfold special_number_b, last_digit.
  assert (Hx_nonneg : 0 <= x) by lia.
  rewrite Z.abs_eq by lia.
  replace (10 <? x) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (first_digit_state_done x first Hfirst Hstate) as Hdone.
  unfold first_digit_value in Hdone.
  rewrite Hdone.
  replace (x mod 10) with last by lia.
  rewrite Z.abs_eq by lia.
  rewrite (odd_false_of_mod2_neq_1 last Hlast_even).
  destruct (Z.odd first); reflexivity.
Qed.

Lemma special_number_false_from_last_rem :
  forall x first last,
    10 < x ->
    0 <= first < 10 ->
    first_digit_state x first ->
    last = Z.rem x 10 ->
    0 <= last < 10 ->
    Z.rem last 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first last Hx Hfirst Hstate Hlast Hlast_range Hlast_even.
  assert (Hx_nonneg : 0 <= x) by lia.
  assert (Hlast_nonneg : 0 <= last) by lia.
  rewrite (rem_eq_mod_nonneg x 10 Hx_nonneg ltac:(lia)) in Hlast.
  rewrite (rem_eq_mod_nonneg last 2 Hlast_nonneg ltac:(lia)) in Hlast_even.
  exact (special_number_false_from_last x first last Hx Hfirst Hstate Hlast Hlast_range Hlast_even).
Qed.

Lemma special_filter_prefix_zero :
  forall nums, special_filter_prefix 0 nums 0.
Proof.
  intros nums.
  unfold special_filter_prefix.
  split.
  - split; [lia | apply Zlength_nonneg].
  - unfold sublist.
    simpl.
    reflexivity.
Qed.

Lemma special_filter_prefix_step_true :
  forall i nums count,
    0 <= i < Zlength nums ->
    special_filter_prefix i nums count ->
    special_number_b (Znth i nums 0) = true ->
    special_filter_prefix (i + 1) nums (count + 1).
Proof.
  intros i nums count Hi Hprefix Hspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [_ Hcount].
  split; [lia |].
  rewrite (sublist_split 0 (i + 1) i nums) by lia.
  rewrite (sublist_single 0 i nums) by lia.
  rewrite filter_app.
  simpl.
  rewrite Hspecial.
  rewrite length_app.
  simpl.
  rewrite Nat2Z.inj_add.
  simpl.
  rewrite <- Hcount.
  lia.
Qed.

Lemma special_filter_prefix_step_false :
  forall i nums count,
    0 <= i < Zlength nums ->
    special_filter_prefix i nums count ->
    special_number_b (Znth i nums 0) = false ->
    special_filter_prefix (i + 1) nums count.
Proof.
  intros i nums count Hi Hprefix Hspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [_ Hcount].
  split; [lia |].
  rewrite (sublist_split 0 (i + 1) i nums) by lia.
  rewrite (sublist_single 0 i nums) by lia.
  rewrite filter_app.
  simpl.
  rewrite Hspecial.
  rewrite length_app.
  simpl.
  rewrite Nat.add_0_r.
  exact Hcount.
Qed.

Lemma count_special_numbers_eq_filter_length :
  forall nums,
    count_special_numbers nums = Z.of_nat (length (filter special_number_b nums)).
Proof.
  induction nums as [| x xs IH]; simpl.
  - reflexivity.
  - destruct (special_number_b x) eqn:Hx; simpl; rewrite IH.
    + remember (length (filter special_number_b xs)) as n eqn:Hn.
      change (1 + Z.of_nat n = Z.of_nat (S n)).
      rewrite Nat2Z.inj_succ.
      lia.
    + reflexivity.
Qed.

Lemma special_filter_prefix_full :
  forall nums count,
    special_filter_prefix (Zlength nums) nums count ->
    problem_146_spec nums count.
Proof.
  intros nums count Hprefix.
  unfold special_filter_prefix, problem_146_spec in *.
  destruct Hprefix as [_ Hcount].
  rewrite count_special_numbers_eq_filter_length.
  rewrite Hcount.
  unfold sublist.
  simpl.
  rewrite firstn_all2.
  - reflexivity.
  - rewrite Zlength_correct. lia.
Qed.
