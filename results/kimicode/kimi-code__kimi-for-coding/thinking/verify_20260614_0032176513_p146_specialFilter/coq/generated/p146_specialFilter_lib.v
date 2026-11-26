Require Import p146_specialFilter.

Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Lia.
Import ListNotations.
Open Scope Z_scope.

From AUXLib Require Import ListLib.

Lemma filter_cons_true :
  forall x xs, special_number_b x = true -> filter special_number_b (x :: xs) = x :: filter special_number_b xs.
Proof.
  intros x xs H. unfold filter at 1. fold filter. rewrite H. reflexivity.
Qed.

Lemma filter_cons_false :
  forall x xs, special_number_b x = false -> filter special_number_b (x :: xs) = filter special_number_b xs.
Proof.
  intros x xs H. unfold filter at 1. fold filter. rewrite H. reflexivity.
Qed.

Lemma Z_of_nat_S :
  forall n : nat, Z.of_nat (S n) = 1 + Z.of_nat n.
Proof.
  intros. rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite Z.add_comm. reflexivity.
Qed.

Lemma count_special_numbers_eq_filter_length :
  forall (l : list Z),
    count_special_numbers l = Z.of_nat (length (filter special_number_b l)).
Proof.
  induction l as [| x xs IH].
  - reflexivity.
  - unfold count_special_numbers at 1; fold count_special_numbers.
    rewrite IH.
    destruct (special_number_b x) eqn:Heq.
    + rewrite filter_cons_true by assumption.
      replace (length (x :: filter special_number_b xs)) with (S (length (filter special_number_b xs))) by reflexivity.
      rewrite Z_of_nat_S. reflexivity.
    + rewrite filter_cons_false by assumption.
      reflexivity.
Qed.

Lemma sublist_0_0_nil :
  forall (l : list Z),
    sublist 0 0 l = nil.
Proof.
  intros.
  unfold sublist.
  simpl. reflexivity.
Qed.

Lemma special_filter_prefix_init :
  forall (input_l : list Z),
    special_filter_prefix 0 input_l 0.
Proof.
  intros. unfold special_filter_prefix.
  split.
  - split; [lia | apply Zlength_nonneg].
  - rewrite sublist_0_0_nil. simpl. reflexivity.
Qed.

Opaque special_number_b.

Lemma special_filter_prefix_step_special :
  forall (i : Z) (input_l : list Z) (num : Z),
    special_filter_prefix i input_l num ->
    0 <= i < Zlength input_l ->
    special_number_b (Znth i input_l 0) = true ->
    special_filter_prefix (i + 1) input_l (num + 1).
Proof.
  intros i input_l num Hprefix Hrange Hspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [Hib Hcount].
  split.
  - lia.
  - rewrite sublist_split with (mid := i) by lia.
    rewrite sublist_single with (d := 0) by lia.
    rewrite filter_app. rewrite app_length.
    rewrite Hcount.
    rewrite filter_cons_true with (xs := []) by exact Hspecial.
    simpl. rewrite Nat2Z.inj_add. lia.
Qed.

Lemma special_filter_prefix_step_not_special :
  forall (i : Z) (input_l : list Z) (num : Z),
    special_filter_prefix i input_l num ->
    0 <= i < Zlength input_l ->
    special_number_b (Znth i input_l 0) = false ->
    special_filter_prefix (i + 1) input_l num.
Proof.
  intros i input_l num Hprefix Hrange Hnotspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [Hib Hcount].
  split.
  - lia.
  - rewrite sublist_split with (mid := i) by lia.
    rewrite sublist_single with (d := 0) by lia.
    rewrite filter_app. rewrite app_length.
    rewrite Hcount.
    rewrite filter_cons_false with (xs := []) by exact Hnotspecial.
    simpl. lia.
Qed.

Transparent special_number_b.

Lemma special_filter_prefix_complete :
  forall (input_l : list Z) (num : Z),
    special_filter_prefix (Zlength input_l) input_l num ->
    problem_146_spec input_l num.
Proof.
  intros input_l num Hprefix.
  unfold special_filter_prefix in Hprefix.
  destruct Hprefix as [_ Hcount].
  unfold problem_146_spec.
  rewrite count_special_numbers_eq_filter_length.
  rewrite sublist_self in Hcount by reflexivity.
  assumption.
Qed.

Lemma first_digit_state_value :
  forall (n d : Z),
    first_digit_state n d ->
    0 <= d < 10 ->
    first_digit_value n = d.
Proof.
  intros n d Hstate Hrange.
  unfold first_digit_state in Hstate.
  destruct Hstate as [fuel [Hle [Hbound Hval]]].
  rewrite Hval.
  destruct fuel.
  - simpl. rewrite Z.mod_small by lia. reflexivity.
  - simpl. destruct (Z_lt_dec d 10).
    + reflexivity.
    + lia.
Qed.

Lemma special_number_b_gt_10 :
  forall (n : Z),
    n > 10 ->
    special_number_b n = true <->
    (Z.odd (first_digit_value n) = true /\ Z.odd (n mod 10) = true).
Proof.
  intros n Hn.
  unfold special_number_b, first_digit_value, last_digit.
  assert (Habs : Z.abs n = n) by (apply Z.abs_eq; lia).
  rewrite Habs.
  assert (Hn10 : (10 <? n) = true) by (apply Z.ltb_lt; lia).
  rewrite Hn10.
  assert (Habsmod : Z.abs (n mod 10) = n mod 10).
  { apply Z.abs_eq. apply Z.mod_pos_bound. lia. }
  rewrite Habsmod.
  rewrite andb_true_iff.
  split; intros [H1 H2]; split; assumption.
Qed.

Lemma Zodd_mod2_iff :
  forall (z : Z),
    0 <= z < 10 ->
    (Z.odd z = true <-> z mod 2 = 1).
Proof.
  intros z Hz.
  rewrite Zmod_odd.
  split; intros H.
  - rewrite H. reflexivity.
  - destruct (Z.odd z) eqn:Heq; try reflexivity.
    simpl in H. discriminate.
Qed.

Lemma msd_fuel_unfold :
  forall (fuel : nat) (n : Z),
    n >= 10 ->
    msd_fuel (S fuel) n = msd_fuel fuel (n / 10).
Proof.
  intros fuel n Hn.
  simpl. destruct (Z_lt_dec n 10); lia.
Qed.

Lemma Z_of_nat_pow10_gt :
  forall k : nat, Z.of_nat k < 10 ^ Z.of_nat k.
Proof.
  induction k as [| k IH].
  - simpl. lia.
  - rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r by lia.
    assert (Hpow : 1 <= 10 ^ Z.of_nat k) by (apply Z.pow_nonneg; lia).
    lia.
Qed.

Lemma Zpow10_gt_z :
  forall z : Z, z > 0 -> z < 10 ^ z.
Proof.
  intros z Hz.
  rewrite <- (Z2Nat.id z) at 1 2 by lia.
  apply Z_of_nat_pow10_gt.
Qed.

Lemma first_digit_state_self :
  forall (n : Z), n > 0 -> first_digit_state n n.
Proof.
  intros n Hn.
  unfold first_digit_state.
  exists (Z.to_nat n).
  split; [lia | split].
  - apply Zpow10_gt_z. lia.
  - reflexivity.
Qed.

Lemma first_digit_state_div10 :
  forall (n first : Z),
    first_digit_state n first ->
    first >= 10 ->
    first_digit_state n (first / 10).
Proof.
  intros n first Hstate Hge.
  unfold first_digit_state in *.
  destruct Hstate as [fuel [Hle [Hbound Hval]]].
  assert (Hfuel : (fuel >= 2)%nat).
  { destruct fuel; try lia. destruct fuel; simpl in Hbound; try lia. lia. }
  exists (fuel - 1)%nat.
  split.
  - lia.
  - split.
    + replace (Z.of_nat (fuel - 1)) with (Z.of_nat fuel - 1) by lia.
      assert (Hpow : 10 ^ (Z.of_nat fuel - 1) = 10 ^ Z.of_nat fuel / 10).
      { rewrite <- Z.pow_sub_r by lia. reflexivity. }
      rewrite Hpow.
      apply Z.div_lt_upper_bound; lia.
    + replace fuel with (S (fuel - 1)) in Hval by lia.
      rewrite msd_fuel_unfold in Hval by lia.
      assumption.
Qed.

Lemma special_number_b_from_first_digit_state :
  forall (x first : Z),
    x > 10 ->
    first_digit_state x first ->
    0 <= first < 10 ->
    Z.odd first = true ->
    Z.odd (x mod 10) = true ->
    special_number_b x = true.
Proof.
  intros x first Hx Hstate Hrange Hodd_f Hodd_l.
  destruct (special_number_b_gt_10 x Hx) as [H _].
  apply H. split.
  - rewrite first_digit_state_value with (d := first); assumption.
  - assumption.
Qed.

Lemma not_special_first_even :
  forall (x first : Z),
    x > 10 ->
    first_digit_state x first ->
    0 <= first < 10 ->
    first mod 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first Hx Hstate Hrange Heven.
  destruct (special_number_b_gt_10 x Hx) as [H _].
  intro Heq. apply H in Heq.
  destruct Heq as [Hodd_f _].
  rewrite first_digit_state_value with (d := first) in Hodd_f; auto.
  apply Zodd_mod2_iff in Hodd_f; auto.
Qed.

Lemma not_special_last_even :
  forall (x first last : Z),
    x > 10 ->
    first_digit_state x first ->
    0 <= first < 10 ->
    last = x mod 10 ->
    last mod 2 <> 1 ->
    special_number_b x = false.
Proof.
  intros x first last Hx Hstate Hrange Hlast Heven.
  destruct (special_number_b_gt_10 x Hx) as [H _].
  intro Heq. apply H in Heq.
  destruct Heq as [_ Hodd_l].
  subst last.
  apply Zodd_mod2_iff in Hodd_l; auto.
  { rewrite Hlast in Hodd_l. contradiction. }
  { rewrite Hlast. apply Z.mod_pos_bound. lia. }
Qed.

Lemma not_special_le10 :
  forall (x : Z), x <= 10 -> special_number_b x = false.
Proof.
  intros x Hx.
  unfold special_number_b.
  assert (H10 : (10 <? x) = false).
  { apply Z.ltb_ge. lia. }
  rewrite H10. simpl. reflexivity.
Qed.
