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
From SimpleC.EE.CAV.verify_20260701_0235131261_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures; try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold special_filter_prefix.
    split; [lia |].
    change (sublist 0 0 input_l) with (@nil Z).
    reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_1 : p146_specialFilter_entail_wit_5_1.
Proof.
  pre_process.
  assert (Hmsd_small : forall fuel current, 0 <= current < 10 -> msd_fuel fuel current = current).
  {
    induction fuel; intros current Hcur; simpl.
    - rewrite Z.mod_small; lia.
    - destruct (Z_lt_dec current 10); [reflexivity | lia].
  }
  assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
  {
    match goal with
    | Hfd : first_digit_state (Znth i input_l 0) first |- _ =>
        unfold first_digit_state in Hfd;
        destruct Hfd as [fuel [_ [_ Hvalue]]]
    end.
    rewrite Hvalue.
    apply Hmsd_small.
    lia.
  }
  unfold first_digit_value in Hfirst_value.
  assert (Hfirst_odd : Z.odd first = true).
  {
    rewrite Zodd_mod.
    rewrite <- (Z.rem_mod_nonneg first 2) by lia.
    match goal with
    | Hodd : first % 2 = 1 |- _ => rewrite Hodd
    end.
    reflexivity.
  }
  assert (Hlast_odd : Z.odd last = true).
  {
    rewrite Zodd_mod.
    rewrite <- (Z.rem_mod_nonneg last 2) by lia.
    match goal with
    | Hodd : last % 2 = 1 |- _ => rewrite Hodd
    end.
    reflexivity.
  }
  assert (Hlast_mod : last = (Znth i input_l 0) mod 10).
  {
    rewrite <- (Z.rem_mod_nonneg (Znth i input_l 0) 10) by lia.
    match goal with
    | Hlast : last = Znth i input_l 0 % 10 |- _ => exact Hlast
    end.
  }
  assert (Hspecial_true : special_number_b (Znth i input_l 0) = true).
  {
    unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    replace (10 <? Znth i input_l 0) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl.
    rewrite Hfirst_value.
    rewrite Hfirst_odd.
    replace (Z.abs (Znth i input_l 0 mod 10)) with last.
    - rewrite Hlast_odd. reflexivity.
    - rewrite <- Hlast_mod. rewrite Z.abs_eq; lia.
  }
  assert (Hprefix_step : special_filter_prefix (i + 1) input_l (num + 1)).
  {
    unfold special_filter_prefix.
    match goal with
    | Hprefix : special_filter_prefix i input_l num |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [Hprefix_range Hprefix_count]
    end.
    split; [lia |].
    rewrite Hprefix_count.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    rewrite Hspecial_true.
    rewrite length_app.
    simpl.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_2 : p146_specialFilter_entail_wit_5_2.
Proof.
  pre_process.
  assert (Hmsd_small : forall fuel current, 0 <= current < 10 -> msd_fuel fuel current = current).
  {
    induction fuel; intros current Hcur; simpl.
    - rewrite Z.mod_small; lia.
    - destruct (Z_lt_dec current 10); [reflexivity | lia].
  }
  assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
  {
    match goal with
    | Hfd : first_digit_state (Znth i input_l 0) first |- _ =>
        unfold first_digit_state in Hfd;
        destruct Hfd as [fuel [_ [_ Hvalue]]]
    end.
    rewrite Hvalue.
    apply Hmsd_small.
    lia.
  }
  unfold first_digit_value in Hfirst_value.
  assert (Hfirst_odd_false : Z.odd first = false).
  {
    rewrite Zodd_mod.
    rewrite <- (Z.rem_mod_nonneg first 2) by lia.
    destruct (Zeq_bool (first % 2) 1) eqn:Heq; [| reflexivity].
    apply Zeq_bool_eq in Heq.
    match goal with
    | Hneq : first % 2 <> 1 |- _ => contradiction
    end.
  }
  assert (Hspecial_false : special_number_b (Znth i input_l 0) = false).
  {
    unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    replace (10 <? Znth i input_l 0) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl.
    rewrite Hfirst_value.
    rewrite Hfirst_odd_false.
    reflexivity.
  }
  assert (Hprefix_step : special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix.
    match goal with
    | Hprefix : special_filter_prefix i input_l num |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [Hprefix_range Hprefix_count]
    end.
    split; [lia |].
    rewrite Hprefix_count.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    rewrite Hspecial_false.
    rewrite length_app.
    simpl.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_3 : p146_specialFilter_entail_wit_5_3.
Proof.
  pre_process.
  assert (Hmsd_small : forall fuel current, 0 <= current < 10 -> msd_fuel fuel current = current).
  {
    induction fuel; intros current Hcur; simpl.
    - rewrite Z.mod_small; lia.
    - destruct (Z_lt_dec current 10); [reflexivity | lia].
  }
  assert (Hfirst_value : first_digit_value (Znth i input_l 0) = first).
  {
    match goal with
    | Hfd : first_digit_state (Znth i input_l 0) first |- _ =>
        unfold first_digit_state in Hfd;
        destruct Hfd as [fuel [_ [_ Hvalue]]]
    end.
    rewrite Hvalue.
    apply Hmsd_small.
    lia.
  }
  unfold first_digit_value in Hfirst_value.
  assert (Hfirst_odd : Z.odd first = true).
  {
    rewrite Zodd_mod.
    rewrite <- (Z.rem_mod_nonneg first 2) by lia.
    match goal with
    | Hodd : first % 2 = 1 |- _ => rewrite Hodd
    end.
    reflexivity.
  }
  assert (Hlast_odd_false : Z.odd last = false).
  {
    rewrite Zodd_mod.
    rewrite <- (Z.rem_mod_nonneg last 2) by lia.
    destruct (Zeq_bool (last % 2) 1) eqn:Heq; [| reflexivity].
    apply Zeq_bool_eq in Heq.
    match goal with
    | Hneq : last % 2 <> 1 |- _ => contradiction
    end.
  }
  assert (Hlast_mod : last = (Znth i input_l 0) mod 10).
  {
    rewrite <- (Z.rem_mod_nonneg (Znth i input_l 0) 10) by lia.
    match goal with
    | Hlast : last = Znth i input_l 0 % 10 |- _ => exact Hlast
    end.
  }
  assert (Hspecial_false : special_number_b (Znth i input_l 0) = false).
  {
    unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    replace (10 <? Znth i input_l 0) with true by (symmetry; apply Z.ltb_lt; lia).
    simpl.
    rewrite Hfirst_value.
    rewrite Hfirst_odd.
    replace (Z.abs (Znth i input_l 0 mod 10)) with last.
    - rewrite Hlast_odd_false. reflexivity.
    - rewrite <- Hlast_mod. rewrite Z.abs_eq; lia.
  }
  assert (Hprefix_step : special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix.
    match goal with
    | Hprefix : special_filter_prefix i input_l num |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [Hprefix_range Hprefix_count]
    end.
    split; [lia |].
    rewrite Hprefix_count.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    rewrite Hspecial_false.
    rewrite length_app.
    simpl.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Proof.
  pre_process.
  assert (Hspecial_false : special_number_b (Znth i input_l 0) = false).
  {
    unfold special_number_b.
    replace (10 <? Znth i input_l 0) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  }
  assert (Hprefix_step : special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix.
    match goal with
    | Hprefix : special_filter_prefix i input_l num |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [Hprefix_range Hprefix_count]
    end.
    split; [lia |].
    rewrite Hprefix_count.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    rewrite Hspecial_false.
    rewrite length_app.
    simpl.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  assert (Hcount_filter :
    forall l, count_special_numbers l = Z.of_nat (length (filter special_number_b l))).
  {
    induction l as [| x xs IH]; simpl.
    - reflexivity.
    - destruct (special_number_b x); simpl; rewrite IH.
      + change (1 + Z.of_nat (Datatypes.length (filter special_number_b xs)) =
          Z.of_nat (S (Datatypes.length (filter special_number_b xs)))).
        rewrite Nat2Z.inj_succ. lia.
      + reflexivity.
  }
  assert (Hspec : problem_146_spec input_l num).
  {
    unfold problem_146_spec.
    match goal with
    | Hprefix : special_filter_prefix i input_l num |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [_ Hprefix_count]
    end.
    assert (Hi : i = Zlength input_l) by lia.
    rewrite Hprefix_count.
    rewrite Hi.
    rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
    rewrite <- Hcount_filter.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - dump_pre_spatial. exact Hspec.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  assert (Hfirst_div_state : first_digit_state (Znth i input_l 0) (Z.quot first 10)).
  {
    match goal with
    | Hfd : first_digit_state (Znth i input_l 0) first |- _ =>
        unfold first_digit_state in Hfd;
        destruct Hfd as [fuel [Hrange [Hbound Hvalue]]]
    end.
    destruct fuel as [| fuel].
    - simpl in Hbound. lia.
    - unfold first_digit_state.
      exists fuel.
      split.
      + rewrite Z.quot_div_nonneg by lia.
        split.
        * apply Z.div_pos; lia.
        * assert (first / 10 <= first).
          { apply Z.div_le_upper_bound; lia. }
          lia.
      + split.
        * rewrite Z.quot_div_nonneg by lia.
          apply Z.div_lt_upper_bound; [lia |].
          replace (10 * 10 ^ Z.of_nat fuel)
            with (Z.pow_pos 10 (Pos.of_succ_nat fuel)).
          { exact Hbound. }
          change (10 ^ Z.of_nat (S fuel) = 10 * 10 ^ Z.of_nat fuel).
          rewrite Nat2Z.inj_succ.
          rewrite Z.pow_succ_r by lia.
          reflexivity.
        * simpl in Hvalue.
          destruct (Z_lt_dec first 10); [lia |].
          rewrite Z.quot_div_nonneg by lia.
          exact Hvalue.
  }
  assert (Hquot_bounds : 0 <= Z.quot first 10 <= Znth i input_l 0).
  {
    rewrite Z.quot_div_nonneg by lia.
    split.
    - apply Z.div_pos; lia.
    - assert (first / 10 <= first).
      { apply Z.div_le_upper_bound; lia. }
      lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  assert (Hmod_bounds : 0 <= (Znth i input_l 0) % 10 < 10).
  { apply Z.rem_bound_pos; lia. }
  assert (Hfirst_state : first_digit_state (Znth i input_l 0) (Znth i input_l 0)).
  {
    unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split; [lia | split].
    - rewrite Z2Nat.id by lia.
      apply Z.pow_gt_lin_r; lia.
    - reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - repeat split_pures;
      try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
Qed.
