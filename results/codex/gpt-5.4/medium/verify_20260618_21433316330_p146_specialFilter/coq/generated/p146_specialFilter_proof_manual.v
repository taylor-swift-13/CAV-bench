Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_21433316330_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p146_specialFilter.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold special_filter_prefix.
    split.
    + rewrite Zlength_correct. lia.
    + rewrite Zsublist_nil by lia. simpl. reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    subst first.
    unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split.
    + lia.
    + split.
      * rewrite Z2Nat.id by lia.
        apply Z.pow_gt_lin_r; lia.
      * reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4 : p146_specialFilter_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    repeat match goal with
    | Hstate : first_digit_state _ _ |- _ =>
        unfold first_digit_state in Hstate;
        destruct Hstate as [fuel [[Hfirst_nonneg Hfirst_le] [Hfirst_bound Hfirst_value]]]
    end.
    destruct fuel as [| fuel'].
    + simpl in Hfirst_bound. lia.
    + exists fuel'.
      split.
      * split.
        -- apply Z.div_pos; lia.
        -- eapply Z.le_trans; [apply Z.div_le_upper_bound; lia | exact Hfirst_le].
      * split.
        -- apply Z.div_lt_upper_bound; try lia.
           rewrite Z.pow_succ_r in Hfirst_bound by lia.
           lia.
        -- simpl in Hfirst_value.
           destruct (Z_lt_dec first 10); [lia |].
           exact Hfirst_value.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_1 : p146_specialFilter_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold special_filter_prefix in *.
      destruct H10 as [Hprefix_range Hprefix_count].
      split.
      * rewrite Zlength_correct in *. lia.
      * rewrite Hprefix_count.
        assert (Hi_len : i < Zlength input_l) by lia.
        replace (sublist 0 (i + 1) input_l)
          with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
        2: {
          rewrite (sublist_split 0 (i + 1) i input_l) by lia.
          rewrite (sublist_single i input_l) by lia.
          reflexivity.
        }
        rewrite filter_app. simpl.
        assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
        {
          unfold first_digit_state in H9.
          destruct H9 as [fuel [[_ _] [_ Hfd]]].
          rewrite <- Hfd.
          destruct fuel; simpl.
          - rewrite Z.mod_small by lia. reflexivity.
          - destruct (Z_lt_dec first 10); [reflexivity | lia].
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = true).
        {
          unfold special_number_b, last_digit.
          rewrite Z.ltb_lt by lia.
          rewrite Z.abs_eq by lia.
          rewrite Hfirst_value.
          rewrite Zodd_mod, H0.
          rewrite Zodd_mod, H.
          rewrite Z.abs_eq by (subst last; pose proof Z.mod_pos_bound (Znth i input_l 0) 10 ltac:(lia); lia).
          reflexivity.
        }
        rewrite Hspecial. simpl. lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold special_filter_prefix in *.
      destruct H10 as [Hprefix_range Hprefix_count].
      split.
      * rewrite Zlength_correct in *. lia.
      * rewrite Hprefix_count.
        assert (Hi_len : i < Zlength input_l) by lia.
        replace (sublist 0 (i + 1) input_l)
          with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
        2: {
          rewrite (sublist_split 0 (i + 1) i input_l) by lia.
          rewrite (sublist_single i input_l) by lia.
          reflexivity.
        }
        rewrite filter_app. simpl.
        assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
        {
          unfold first_digit_state in H9.
          destruct H9 as [fuel [[_ _] [_ Hfd]]].
          rewrite <- Hfd.
          destruct fuel; simpl.
          - rewrite Z.mod_small by lia. reflexivity.
          - destruct (Z_lt_dec first 10); [reflexivity | lia].
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b, last_digit.
          rewrite Z.ltb_lt by lia.
          rewrite Z.abs_eq by lia.
          rewrite Hfirst_value.
          rewrite Zodd_mod, H.
          destruct (Z.odd first); reflexivity.
        }
        rewrite Hspecial. simpl. lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_3 : p146_specialFilter_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold special_filter_prefix in *.
      destruct H10 as [Hprefix_range Hprefix_count].
      split.
      * rewrite Zlength_correct in *. lia.
      * rewrite Hprefix_count.
        assert (Hi_len : i < Zlength input_l) by lia.
        replace (sublist 0 (i + 1) input_l)
          with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
        2: {
          rewrite (sublist_split 0 (i + 1) i input_l) by lia.
          rewrite (sublist_single i input_l) by lia.
          reflexivity.
        }
        rewrite filter_app. simpl.
        assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
        {
          unfold first_digit_state in H10.
          destruct H10 as [fuel [[_ _] [_ Hfd]]].
          rewrite <- Hfd.
          destruct fuel; simpl.
          - rewrite Z.mod_small by lia. reflexivity.
          - destruct (Z_lt_dec first 10); [reflexivity | lia].
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b, last_digit.
          rewrite Z.ltb_lt by lia.
          rewrite Z.abs_eq by lia.
          rewrite Hfirst_value.
          rewrite Zodd_mod, H0.
          rewrite Zodd_mod, H.
          destruct (Z.odd last); reflexivity.
        }
        rewrite Hspecial. simpl. lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_4 : p146_specialFilter_entail_wit_6_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold special_filter_prefix in *.
      destruct H7 as [Hprefix_range Hprefix_count].
      split.
      * rewrite Zlength_correct in *. lia.
      * rewrite Hprefix_count.
        assert (Hi_len : i < Zlength input_l) by lia.
        replace (sublist 0 (i + 1) input_l)
          with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
        2: {
          rewrite (sublist_split 0 (i + 1) i input_l) by lia.
          rewrite (sublist_single i input_l) by lia.
          reflexivity.
        }
        rewrite filter_app. simpl.
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b.
          rewrite Z.ltb_ge by lia.
          reflexivity.
        }
        rewrite Hspecial. simpl. lia.
Qed.

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_146_spec, special_filter_prefix in *.
      destruct H6 as [Hprefix_range Hprefix_count].
      assert (Hi_eq : i = nums_size_pre) by lia.
      subst i.
      rewrite Hprefix_count.
      rewrite sublist_self by assumption.
      assert (Hcount_eq :
        forall l, count_special_numbers l = Z.of_nat (length (filter special_number_b l))).
      {
        intro l.
        induction l as [| a l IH]; simpl; [reflexivity |].
        rewrite IH.
        destruct (special_number_b a); lia.
      }
      rewrite <- Hcount_eq.
      reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_15 : p146_specialFilter_safety_wit_15.
Proof.
  pre_process.
  repeat match goal with
  | H: special_filter_prefix _ _ _ |- _ =>
      unfold special_filter_prefix in H; destruct H as [Hprefix_range Hprefix_count]
  end.
  assert (Hnum_nonneg : 0 <= num).
  {
    rewrite Hprefix_count.
    apply Zle_0_nat.
  }
  assert (Hnum_le_i : num <= i).
  {
    assert (Hfilter_le :
      (Datatypes.length (filter special_number_b (sublist 0 i input_l)) <= Z.to_nat i)%nat).
    {
      eapply Nat.le_trans.
      - apply filter_length_le.
      - rewrite sublist_length by (destruct Hprefix_range; lia).
        replace (Z.to_nat (i - 0)) with (Z.to_nat i) by lia.
        lia.
    }
    assert (Hfilter_le_z :
      Z.of_nat (Datatypes.length (filter special_number_b (sublist 0 i input_l))) <=
      Z.of_nat (Z.to_nat i)).
    {
      apply (proj1 (Nat2Z.inj_le _ _)).
      exact Hfilter_le.
    }
    assert (Hi_nat : i = Z.of_nat (Z.to_nat i))
      by (rewrite Z2Nat.id by (destruct Hprefix_range; lia); reflexivity).
    rewrite Hprefix_count.
    rewrite Hi_nat at 2.
    exact Hfilter_le_z.
  }
  prop_apply (store_int_range (&("nums_size")) nums_size_pre).
  Intros.
  match goal with
  | Hrange : Int.min_signed <= nums_size_pre <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in Hrange;
      change Int.max_signed with 2147483647 in Hrange
  end.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.
