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
From SimpleC.EE.CAV.verify_20260619_1851307440_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import Lia.
Require Import p146_specialFilter.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Import ListNotations.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold special_filter_prefix.
    split; [lia|].
    unfold sublist.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split; [lia|].
    split.
    + assert (0 <= Znth i input_l 0 <= INT_MAX).
      { match goal with
        | H : special_filter_int_range input_l |- _ =>
            unfold special_filter_int_range, special_scalar_int_range in H;
            specialize (H i ltac:(lia)); lia
        end. }
      replace (Znth i input_l 0) with (Z.of_nat (Z.to_nat (Znth i input_l 0))) at 1 by lia.
      apply Z.pow_gt_lin_r; lia.
    + reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | H : first_digit_state (Znth i input_l 0) first |- _ =>
        unfold first_digit_state in H;
        destruct H as [fuel [Hcur [Hbound Hmsd]]]
    end.
    unfold first_digit_value in *.
    destruct fuel as [| fuel']; simpl in Hbound; try lia.
    exists fuel'.
    split.
    + split.
      * apply Z.quot_pos; lia.
      * assert (first ÷ 10 < first) by (apply Z.quot_lt; lia).
        lia.
    + split.
      * apply Z.quot_lt_upper_bound; try lia.
        replace (10 * 10 ^ Z.of_nat fuel') with (10 ^ Z.of_nat (S fuel')).
        -- exact Hbound.
        -- rewrite Nat2Z.inj_succ.
           rewrite Z.pow_succ_r by lia.
           reflexivity.
      * unfold first_digit_value.
        simpl in Hmsd. destruct (Z_lt_dec first 10); try lia.
        rewrite Z.quot_div_nonneg by lia.
        exact Hmsd.
Qed.

Lemma special_number_b_true_from_digits : forall n first last,
  n > 10 ->
  last = n mod 10 ->
  first_digit_state n first ->
  0 < first ->
  first < 10 ->
  first mod 2 = 1 ->
  last mod 2 = 1 ->
  special_number_b n = true.
Proof.
  intros n first last Hn Hlast Hstate Hfirst Hfirstodd Hlastodd.
  unfold special_number_b.
  replace (10 <? n)%Z with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.abs n) with n by lia.
  unfold first_digit_state in Hstate.
  destruct Hstate as [fuel [_ [_ Hmsd]]].
  unfold first_digit_value in Hmsd.
  assert (0 <= first mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  rewrite Zmod_odd in Hfirstodd.
  destruct (Z.odd first); try lia.
  rewrite Hmsd.
  destruct fuel; simpl.
  - rewrite Hfirstodd. rewrite Hlast.
    rewrite Zmod_odd in Hlastodd.
    destruct (Z.odd (n mod 10)); try lia. reflexivity.
  - destruct (Z_lt_dec first 10); try lia.
    rewrite Hfirstodd. rewrite Hlast.
    rewrite Zmod_odd in Hlastodd.
    destruct (Z.odd (n mod 10)); try lia. reflexivity.
Qed.

Lemma special_number_b_false_from_first_not_odd : forall n first last,
  n > 10 ->
  last = n mod 10 ->
  first_digit_state n first ->
  0 < first ->
  first < 10 ->
  first mod 2 <> 1 ->
  special_number_b n = false.
Proof.
  intros n first last Hn Hlast Hstate Hfirst Hfirstodd.
  unfold special_number_b.
  replace (10 <? n)%Z with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.abs n) with n by lia.
  unfold first_digit_state in Hstate.
  destruct Hstate as [fuel [_ [_ Hmsd]]].
  unfold first_digit_value in Hmsd.
  rewrite Hmsd.
  assert (0 <= first mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  rewrite Zmod_odd in Hfirstodd.
  destruct (Z.odd first); try lia; reflexivity.
Qed.

Lemma special_number_b_false_from_last_not_odd : forall n first last,
  n > 10 ->
  last = n mod 10 ->
  first_digit_state n first ->
  0 < first ->
  first < 10 ->
  first mod 2 = 1 ->
  last mod 2 <> 1 ->
  special_number_b n = false.
Proof.
  intros n first last Hn Hlast Hstate Hfirst Hfirstodd Hlastodd.
  unfold special_number_b.
  replace (10 <? n)%Z with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.abs n) with n by lia.
  unfold first_digit_state in Hstate.
  destruct Hstate as [fuel [_ [_ Hmsd]]].
  unfold first_digit_value in Hmsd.
  rewrite Hmsd.
  assert (0 <= first mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  rewrite Zmod_odd in Hfirstodd.
  destruct (Z.odd first); try lia.
  rewrite Hlast.
  rewrite Zmod_odd in Hlastodd.
  destruct (Z.odd (n mod 10)); try lia; reflexivity.
Qed.

Lemma special_number_b_false_from_not_gt10 : forall n,
  n <= 10 -> special_number_b n = false.
Proof.
  intros n Hn. unfold special_number_b. replace (10 <? n)%Z with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma prefix_step_true : forall i input_l num,
  0 <= i < Zlength input_l ->
  special_filter_prefix i input_l num ->
  special_number_b (Znth i input_l 0) = true ->
  special_filter_prefix (i + 1) input_l (num + 1).
Proof.
  intros i input_l num Hi Hprefix Hspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [Hrange Hnum].
  split; [lia|].
  rewrite Hnum.
  rewrite (sublist_split 0 (i+1) i input_l) by lia.
  rewrite sublist_single with (d:=0) by lia.
  rewrite filter_app, Hspecial.
  simpl. rewrite app_length. simpl. lia.
Qed.

Lemma prefix_step_false : forall i input_l num,
  0 <= i < Zlength input_l ->
  special_filter_prefix i input_l num ->
  special_number_b (Znth i input_l 0) = false ->
  special_filter_prefix (i + 1) input_l num.
Proof.
  intros i input_l num Hi Hprefix Hspecial.
  unfold special_filter_prefix in *.
  destruct Hprefix as [Hrange Hnum].
  split; [lia|].
  rewrite Hnum.
  rewrite (sublist_split 0 (i+1) i input_l) by lia.
  rewrite sublist_single with (d:=0) by lia.
  rewrite filter_app, Hspecial.
  simpl. rewrite app_length. simpl. lia.
Qed.
