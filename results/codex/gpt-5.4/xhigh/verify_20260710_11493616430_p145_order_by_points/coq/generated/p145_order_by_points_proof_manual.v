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
From SimpleC.EE.CAV.verify_20260710_11493616430_p145_order_by_points Require Import p145_order_by_points_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p145_order_by_points.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process_default. Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process_default. Qed.

Lemma proof_of_signed_digit_score_safety_wit_14 : signed_digit_score_safety_wit_14.
Proof.
  pre_process_default.
  match goal with
  | Hhp: highest_power10_state _ _ _ _ |- _ =>
      unfold highest_power10_state in Hhp;
      destruct Hhp as [_ [Ht [Hp [_ _]]]];
      destruct Ht as [_ Ht];
      destruct Hp as [Hp_lo Hp_hi]
  end;
  entailer!.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_16 : signed_digit_score_safety_wit_16.
Proof.
  pre_process_default.
  match goal with
  | Hhp: highest_power10_state _ _ _ _ |- _ =>
      unfold highest_power10_state in Hhp;
      destruct Hhp as [_ [Ht [Hp [_ _]]]];
      destruct Ht as [_ Ht];
      destruct Hp as [Hp_lo Hp_hi]
  end;
  entailer!.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_18 : signed_digit_score_safety_wit_18.
Proof.
  pre_process_default.
  match goal with
  | Hhp: highest_power10_state _ _ _ _ |- _ =>
      unfold highest_power10_state in Hhp;
      destruct Hhp as [_ [_ [Hp [_ _]]]];
      destruct Hp as [Hp_lo Hp_hi]
  end;
  entailer!.
Qed.

Lemma proof_of_signed_digit_score_safety_wit_22 : signed_digit_score_safety_wit_22.
Proof.
  pre_process_default.
  match goal with
  | Htail: signed_digit_tail_state _ _ _ |- _ =>
      unfold signed_digit_tail_state in Htail;
      destruct Htail as [_ [Hsum_lo [fuel [_ [Hdigits_nonneg [Hsum_hi _]]]]]]
  end;
  entailer!.
  - assert (Hrem: (0 <= t % 10 < 10)%Z) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hrem_lo _].
    apply Z.le_trans with (m := sum).
    + apply Z.le_trans with (m := -100).
      * vm_compute; easy.
      * exact Hsum_lo.
    + rewrite <- Z.add_0_r at 1.
      apply Zplus_le_compat_l.
      exact Hrem_lo.
  - assert (Hrem: (0 <= t % 10 < 10)%Z) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [_ Hrem_hi].
    assert (Hsum_upper: (sum <= 100)%Z).
    {
      apply Z.le_trans with (m := sum + sum_digits_pos_fuel fuel t).
      - rewrite <- Z.add_0_r at 1.
        apply Zplus_le_compat_l.
        exact Hdigits_nonneg.
      - exact Hsum_hi.
    }
    apply Z.le_trans with (m := (100 + 9)%Z).
    + apply Z.add_le_mono.
      * exact Hsum_upper.
      * apply Z.lt_le_pred in Hrem_hi.
        exact Hrem_hi.
    + vm_compute; easy.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_1 : signed_digit_score_entail_wit_1.
Proof.
  pre_process_default.
  unfold first_digit_state_145, first_digit_value_145, digit_fuel_145.
  entailer!.
  exists 8%nat.
  split.
  - rewrite H.
    split.
    + apply Z.abs_nonneg.
    + lia.
  - split.
    + rewrite H.
      exact H3.
    + rewrite H.
      reflexivity.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_2 : signed_digit_score_entail_wit_2.
Proof.
  pre_process_default.
  unfold first_digit_state_145, first_digit_value_145 in H5 |- *.
  entailer!.
  - destruct H5 as [fuel [Hrange [Hpow Hmsd]]].
    destruct fuel as [|fuel'].
    + lia.
    + exists fuel'.
      split.
      * split.
        -- apply Z.quot_pos; lia.
        -- apply Z.quot_le_upper_bound; lia.
      * split.
        -- rewrite Nat2Z.inj_succ in Hpow.
           rewrite Z.pow_succ_r in Hpow by lia.
           apply Z.quot_lt_upper_bound; lia.
        -- simpl in Hmsd.
           destruct (Z_lt_le_dec t 10).
           ++ lia.
           ++ assert (Hquot_div: t ÷ 10 = t / 10).
              { apply Z.quot_div_nonneg; lia. }
              rewrite Hquot_div.
              exact Hmsd.
  - apply Z.quot_le_upper_bound; lia.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_4_1 : signed_digit_score_entail_wit_4_1.
Proof.
  pre_process_default.
  Left.
  entailer!.
  - replace (sum + first_d) with first_d by lia.
    entailer!.
  - rewrite H1.
    exact H5.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_6_1 : signed_digit_score_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_6_2 : signed_digit_score_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_signed_digit_score_entail_wit_7 : signed_digit_score_entail_wit_7.
Proof.
  pre_process_default.
  unfold highest_power10_state in H2 |- *.
  entailer!.
  destruct H2 as [_ [_ [_ [_ [fuel [Hloop Htail]]]]]].
  destruct fuel as [|fuel'].
  - simpl in Hloop.
    lia.
  - exists fuel'.
    split.
    + simpl in Hloop.
      replace (Z.leb (p * 10) t) with true in Hloop by (symmetry; apply Z.leb_le; lia).
      exact Hloop.
    + simpl.
      simpl in Htail.
      replace (Z.leb (p * 10) t) with true in Htail by (symmetry; apply Z.leb_le; lia).
      exact Htail.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_9 : signed_digit_score_entail_wit_9.
Proof.
  pre_process_default.
  unfold highest_power10_state in H2 |- *.
  entailer!.
  - change (signed_digit_tail_state x_pre (Z.rem t p) sum).
    destruct H2 as [_ [_ [_ [_ [fuel [Hloop Htail]]]]]].
    replace (Z.rem t p) with (Z.rem t (highest_power10_loop_145 fuel t p)).
    + exact Htail.
    + destruct fuel as [|fuel']; simpl.
      * reflexivity.
      * replace (Z.leb (p * 10) t) with false by (symmetry; apply Z.leb_gt; lia).
        reflexivity.
  - destruct H2 as [_ [[_ Ht_hi] [[Hp_lo Hp_hi] _]]].
    assert (Hrem: (0 <= Z.rem t p < p)%Z) by (apply Z.rem_bound_pos; lia).
    lia.
  - destruct H2 as [_ [[_ Ht_hi] [[Hp_lo Hp_hi] _]]].
    assert (Hrem: (0 <= Z.rem t p < p)%Z) by (apply Z.rem_bound_pos; lia).
    lia.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_10_1 : signed_digit_score_entail_wit_10_1.
Proof.
  pre_process_default.
  assert (Horig_lt : Zabs x_pre < 10) by (rewrite <- H3; exact H).
  assert (Hzabs_neg : Zabs x_pre = - x_pre).
  { unfold Zabs. destruct (Z_lt_ge_dec x_pre 0); lia. }
  assert (Hx_lo : INT_MIN < x_pre).
  { change (-2147483648 < x_pre)%Z. rewrite Hzabs_neg in H2. lia. }
  assert (Hx_hi : x_pre < INT_MAX).
  { change (x_pre < 2147483647)%Z. lia. }
  assert (Hmsd_eq : msd_fuel digit_fuel_145 (Zabs x_pre) = first_d).
  {
    unfold first_digit_state_145, first_digit_value_145 in H4.
    destruct H4 as [fuel [_ [_ Hmsd]]].
    assert (Hcurr : msd_fuel fuel first_d = first_d).
    {
      destruct fuel as [|fuel'].
      - simpl. rewrite Z.mod_small; lia.
      - simpl. destruct (Z_lt_le_dec first_d 10); [reflexivity|lia].
    }
    rewrite Hmsd.
    exact Hcurr.
  }
  entailer!.
  unfold signed_digit_tail_state.
  split; [lia|].
  split; [lia|].
  exists 1%nat.
  simpl.
  split; [lia|].
  split; [lia|].
  split; [lia|].
  unfold sum_digits.
  replace (Z.abs x_pre) with (Zabs x_pre) by reflexivity.
  destruct (Z_ge_dec x_pre 0) as [Hnonneg|_].
  - lia.
  - destruct (Z.leb 10 (Zabs x_pre)) eqn:Hzleb.
    + apply Z.leb_le in Hzleb. lia.
    + rewrite H6. rewrite Hmsd_eq. reflexivity.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_10_2 : signed_digit_score_entail_wit_10_2.
Proof.
  pre_process_default.
  assert (Horig_lt : Zabs x_pre < 10) by (rewrite <- H3; exact H).
  assert (Hzabs_pos : Zabs x_pre = x_pre).
  { unfold Zabs. destruct (Z_lt_ge_dec x_pre 0); lia. }
  assert (Hx_lo : INT_MIN < x_pre).
  { change (-2147483648 < x_pre)%Z. lia. }
  assert (Hx_hi : x_pre < INT_MAX).
  { change (x_pre < 2147483647)%Z. rewrite <- Hzabs_pos in H2. lia. }
  assert (Hmsd_eq : msd_fuel digit_fuel_145 (Zabs x_pre) = first_d).
  {
    unfold first_digit_state_145, first_digit_value_145 in H4.
    destruct H4 as [fuel [_ [_ Hmsd]]].
    assert (Hcurr : msd_fuel fuel first_d = first_d).
    {
      destruct fuel as [|fuel'].
      - simpl. rewrite Z.mod_small; lia.
      - simpl. destruct (Z_lt_le_dec first_d 10); [reflexivity|lia].
    }
    rewrite Hmsd.
    exact Hcurr.
  }
  entailer!.
  unfold signed_digit_tail_state.
  split; [lia|].
  split; [lia|].
  exists 1%nat.
  simpl.
  split; [lia|].
  split; [lia|].
  split; [lia|].
  unfold sum_digits.
  replace (Z.abs x_pre) with (Zabs x_pre) by reflexivity.
  destruct (Z_ge_dec x_pre 0) as [_|Hneg].
  2: lia.
  destruct (Z.leb 10 (Zabs x_pre)) eqn:Hzleb.
  - apply Z.leb_le in Hzleb. lia.
  - rewrite Hmsd_eq. reflexivity.
Qed.

Lemma proof_of_signed_digit_score_entail_wit_12 : signed_digit_score_entail_wit_12.
Proof.
  pre_process_default.
  unfold signed_digit_tail_state in H5.
  destruct H5 as [[Ht_lo Ht_hi] [Hsum_lo [fuel [Hpow [Hdigits_nonneg [Hsum_hi Hloop]]]]]].
  destruct fuel as [|fuel'].
  - simpl in Hpow. lia.
  - assert (Hquot_div : t ÷ 10 = t / 10) by (apply Z.quot_div_nonneg; lia).
    assert (Hrem_mod : t % 10 = t mod 10) by (apply Z.rem_mod_nonneg; lia).
    assert (Hsum_digits_nonneg : forall n z, 0 <= z -> 0 <= sum_digits_pos_fuel n z).
    {
      induction n as [|n IH]; intros z Hz; simpl.
      - lia.
      - destruct (Z_le_gt_dec z 0) as [Hle|Hgt].
        + lia.
        + assert (Hmod : 0 <= z mod 10 < 10) by (apply Z.mod_pos_bound; lia).
          assert (Hdiv : 0 <= z / 10) by (apply Z.div_pos; lia).
          specialize (IH _ Hdiv).
          lia.
    }
    assert (Htail_nonneg : 0 <= sum_digits_pos_fuel fuel' (t / 10)).
    {
      apply Hsum_digits_nonneg.
      apply Z.div_pos; lia.
    }
    entailer!.
    unfold signed_digit_tail_state.
    split.
    + split.
      * apply Z.quot_pos; lia.
      * rewrite Hquot_div.
        apply Z.div_lt_upper_bound; lia.
    + split.
      * rewrite Hrem_mod.
        assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
        lia.
      * exists fuel'.
        split.
        -- rewrite Hquot_div.
           rewrite Nat2Z.inj_succ in Hpow.
           replace (Z.of_nat fuel' + 1) with (Z.succ (Z.of_nat fuel')) in Hpow by lia.
           rewrite Z.pow_succ_r in Hpow by lia.
           apply Z.div_lt_upper_bound; lia.
        -- split.
           ++ rewrite Hquot_div.
              exact Htail_nonneg.
           ++ split.
              ** rewrite Hquot_div, Hrem_mod.
                 simpl in Hsum_hi.
                 destruct (Z_le_gt_dec t 0) as [Hle|Hgt0].
                 { lia. }
                 lia.
              ** rewrite Hquot_div, Hrem_mod.
                 simpl in Hloop.
                 assert (Hzleb_false : (t <=? 0) = false) by (apply Z.leb_gt; lia).
                 rewrite Hzleb_false in Hloop.
                 exact Hloop.
Qed.

Lemma proof_of_signed_digit_score_return_wit_1 : signed_digit_score_return_wit_1.
Proof.
  pre_process_default.
  unfold signed_digit_tail_state in H5.
  destruct H5 as [[Ht_lo Ht_hi] [Hsum_lo [fuel [Hpow [Hdigits_nonneg [Hsum_hi Hloop]]]]]].
  assert (Ht0 : t = 0) by lia.
  assert (Hsum_le_100 : sum <= 100).
  {
    apply Z.le_trans with (m := sum + sum_digits_pos_fuel fuel t).
    - lia.
    - exact Hsum_hi.
  }
  assert (Hsum_eq : sum = sum_digits x_pre).
  {
    rewrite Ht0 in Hloop.
    destruct fuel as [|fuel'].
    - exact Hloop.
    - simpl in Hloop. exact Hloop.
  }
  unfold signed_digit_score_result.
  entailer!.
Qed.

Lemma proof_of_signed_digit_score_partial_solve_wit_3_pure : signed_digit_score_partial_solve_wit_3_pure.
Proof. pre_process_default. Qed.

Lemma proof_of_p145_order_by_points_entail_wit_1 : p145_order_by_points_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_2 : p145_order_by_points_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_3 : p145_order_by_points_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_4 : p145_order_by_points_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_5 : p145_order_by_points_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_6_1 : p145_order_by_points_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_entail_wit_6_2 : p145_order_by_points_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_return_wit_1 : p145_order_by_points_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p145_order_by_points_partial_solve_wit_7_pure : p145_order_by_points_partial_solve_wit_7_pure.
Proof.
  pre_process_default.
  match goal with
  | Hrange: order_by_points_int_range ?input_l,
    Hi_lo: 0 <= ?i,
    Hi_hi: ?i < ?nums_size_pre,
    Hlen: ?nums_size_pre = Zlength ?input_l |- _ =>
      unfold order_by_points_int_range in Hrange;
      pose proof (Hrange i) as Hi_range;
      rewrite <- Hlen in Hi_range;
      specialize (Hi_range ltac:(lia));
      destruct Hi_range as [[Hi_min Hi_max] Hi_abs]
  end.
  entailer!; lia.
Qed.

Lemma proof_of_p145_order_by_points_partial_solve_wit_19_pure : p145_order_by_points_partial_solve_wit_19_pure.
Proof. Admitted.
