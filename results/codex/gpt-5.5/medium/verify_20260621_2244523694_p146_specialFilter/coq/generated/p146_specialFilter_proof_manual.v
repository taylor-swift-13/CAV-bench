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
From SimpleC.EE.CAV.verify_20260621_2244523694_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260621_2244523694_p146_specialFilter.deps Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_safety_wit_15 : p146_specialFilter_safety_wit_15.
Proof.
  pre_process.
  assert (Hnum_bound: 0 <= num <= i).
  {
    unfold special_filter_prefix in H6.
    destruct H6 as [[Hi0 Hile] Hnum].
    rewrite Hnum.
    assert (Hlen:
      Z.of_nat (length (filter special_number_b (sublist 0 i input_l))) <=
      Z.of_nat (length (sublist 0 i input_l))).
    {
      apply Nat2Z.inj_le.
      apply filter_length_le.
    }
    rewrite <- (Zlength_correct (sublist 0 i input_l)) in Hlen.
    rewrite Zlength_sublist in Hlen by lia.
    split.
    - apply Nat2Z.is_nonneg.
    - assert (Hiz: i - 0 = i) by lia.
      rewrite Hiz in Hlen.
      exact Hlen.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity;
    try (unfold problem_146_pre in *; exact I);
    try (unfold special_filter_prefix; split; [lia | reflexivity]);
    try cancel (IntArray.full nums_pre nums_size_pre input_l).
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
  - unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split; [lia | split; [| reflexivity]].
    rewrite Z2Nat.id by lia.
    apply Z.pow_gt_lin_r; lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_5 : p146_specialFilter_entail_wit_5.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
  unfold first_digit_state in *.
  destruct H10 as [fuel [[Hfirst_nonneg Hfirst_le] [Hpow Hmsd]]].
  destruct fuel as [| fuel].
  - simpl in Hpow. lia.
  - exists fuel.
    split.
    + split.
      * apply Z.quot_pos; lia.
      * transitivity first; [apply Z.quot_le_upper_bound; lia | lia].
    + split.
      * rewrite Nat2Z.inj_succ in Hpow.
        rewrite Z.pow_succ_r in Hpow by lia.
        apply Z.quot_lt_upper_bound; lia.
      * simpl in Hmsd.
        destruct (Z_lt_dec first 10); [lia |].
        rewrite Z.quot_div_nonneg by lia.
        exact Hmsd.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_6 : p146_specialFilter_entail_wit_6.
Proof.
  pre_process.
  assert (Hfd: first_digit_value (Znth i input_l 0) = first).
  {
    unfold first_digit_state in H12.
    destruct H12 as [fuel [[Hfirst_nonneg Hfirst_le] [Hpow Hmsd]]].
    unfold first_digit_value in Hmsd.
    destruct fuel as [| fuel].
    - simpl in Hmsd.
      rewrite Z.mod_small in Hmsd by lia.
      exact Hmsd.
    - simpl in Hmsd.
      destruct (Z_lt_dec first 10); [exact Hmsd | lia].
  }
  assert (Hspecial: special_number_c (Znth i input_l 0)).
  {
    assert (Hfirst_nonneg_outer: 0 <= first).
    {
      unfold first_digit_state in H12.
      destruct H12 as [? [[? ?] ?]].
      lia.
    }
    rewrite Z.rem_mod_nonneg in H0 by lia.
    rewrite Z.rem_mod_nonneg in H10 by lia.
    assert (Hlast_nonneg: 0 <= last).
    {
      rewrite H10.
      apply Z.mod_pos_bound; lia.
    }
    rewrite Z.rem_mod_nonneg in H by lia.
    unfold special_number_c, special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    assert (Hgt: (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
    rewrite Hgt.
    change (msd_fuel (Z.to_nat (Znth i input_l 0)) (Znth i input_l 0))
      with (first_digit_value (Znth i input_l 0)).
    rewrite Hfd.
    assert (Hfirst_odd: Z.odd first = true).
    {
      rewrite Zodd_mod.
      apply Zeq_is_eq_bool.
      exact H0.
    }
    rewrite Hfirst_odd.
    simpl.
    rewrite Z.abs_eq.
    - rewrite Zodd_mod.
      rewrite <- H10.
      rewrite H.
      reflexivity.
    - apply Z.mod_pos_bound; lia.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_7 : p146_specialFilter_entail_wit_7.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
  unfold special_filter_prefix in *.
  destruct H6 as [[Hi0 Hile] Hnum].
  split; [lia |].
  rewrite Hnum.
  unfold special_number_c in H7.
  assert (Hsub: sublist 0 (i + 1) input_l =
                sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  rewrite Hsub, filter_app.
  simpl.
  rewrite H7.
  simpl.
  rewrite length_app.
  simpl.
  rewrite Nat2Z.inj_add.
  simpl.
  lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_8_1 : p146_specialFilter_entail_wit_8_1.
Proof.
  pre_process.
  assert (Hfd: first_digit_value (Znth i input_l 0) = first).
  {
    unfold first_digit_state in H11.
    destruct H11 as [fuel [[Hfirst_nonneg Hfirst_le] [Hpow Hmsd]]].
    unfold first_digit_value in Hmsd.
    destruct fuel as [| fuel].
    - simpl in Hmsd.
      rewrite Z.mod_small in Hmsd by lia.
      exact Hmsd.
    - simpl in Hmsd.
      destruct (Z_lt_dec first 10); [exact Hmsd | lia].
  }
  assert (Hnot: not_special_number_c (Znth i input_l 0)).
  {
    assert (Hfirst_nonneg_outer: 0 <= first).
    {
      unfold first_digit_state in H11.
      destruct H11 as [? [[? ?] ?]].
      lia.
    }
    rewrite Z.rem_mod_nonneg in H by lia.
    unfold not_special_number_c, special_number_b.
    rewrite Z.abs_eq by lia.
    assert (Hgt: (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
    rewrite Hgt.
    change (msd_fuel (Z.to_nat (Znth i input_l 0)) (Znth i input_l 0))
      with (first_digit_value (Znth i input_l 0)).
    rewrite Hfd.
    destruct (Z.odd first) eqn:Hodd; [| reflexivity].
    exfalso.
    apply H.
    rewrite Zodd_mod in Hodd.
    apply Zeq_is_eq_bool.
    exact Hodd.
  }
  assert (Hprefix_next: special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix in *.
    destruct H8 as [[Hi0 Hile] Hnum].
    split; [lia |].
    rewrite Hnum.
    assert (Hsub: sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    unfold not_special_number_c in Hnot.
    rewrite Hsub, filter_app.
    simpl.
    rewrite Hnot.
    rewrite length_app.
    simpl.
    rewrite Nat2Z.inj_add.
    simpl.
    lia.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_8_2 : p146_specialFilter_entail_wit_8_2.
Proof.
  pre_process.
  assert (Hnot: not_special_number_c (Znth i input_l 0)).
  {
    rewrite Z.rem_mod_nonneg in H10 by lia.
    assert (Hlast_nonneg: 0 <= last).
    {
      rewrite H10.
      apply Z.mod_pos_bound; lia.
    }
    rewrite Z.rem_mod_nonneg in H by lia.
    unfold not_special_number_c, special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    assert (Hgt: (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
    rewrite Hgt.
    rewrite Z.abs_eq.
    - assert (Hodd_last_false: Z.odd (Znth i input_l 0 mod 10) = false).
      {
        destruct (Z.odd (Znth i input_l 0 mod 10)) eqn:Hodd; [| reflexivity].
        exfalso.
        apply H.
        rewrite Zodd_mod in Hodd.
        rewrite <- H10 in Hodd.
        apply Zeq_is_eq_bool.
        exact Hodd.
      }
      rewrite Hodd_last_false.
      repeat rewrite andb_false_r.
      destruct (Z.odd (msd_fuel (Z.to_nat (Znth i input_l 0)) (Znth i input_l 0))); reflexivity.
    - apply Z.mod_pos_bound; lia.
  }
  assert (Hprefix_next: special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix in *.
    destruct H9 as [[Hi0 Hile] Hnum].
    split; [lia |].
    rewrite Hnum.
    assert (Hsub: sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    unfold not_special_number_c in Hnot.
    rewrite Hsub, filter_app.
    simpl.
    rewrite Hnot.
    rewrite length_app.
    simpl.
    rewrite Nat2Z.inj_add.
    simpl.
    lia.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_9 : p146_specialFilter_entail_wit_9.
Proof.
  pre_process.
  assert (Hnot: not_special_number_c (Znth i input_l 0)).
  {
    unfold not_special_number_c, special_number_b.
    assert (Hle: (10 <? Znth i input_l 0) = false) by (apply Z.ltb_ge; lia).
    rewrite Hle.
    reflexivity.
  }
  assert (Hprefix_next: special_filter_prefix (i + 1) input_l num).
  {
    unfold special_filter_prefix in *.
    destruct H7 as [[Hi0 Hile] Hnum].
    split; [lia |].
    rewrite Hnum.
    assert (Hsub: sublist 0 (i + 1) input_l =
                  sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
    {
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    }
    unfold not_special_number_c in Hnot.
    rewrite Hsub, filter_app.
    simpl.
    rewrite Hnot.
    rewrite length_app.
    simpl.
    rewrite Nat2Z.inj_add.
    simpl.
    lia.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  assert (Hcount: forall l,
    count_special_numbers l =
    Z.of_nat (length (filter special_number_b l))).
  {
    induction l as [| x xs IH]; simpl; [reflexivity |].
    destruct (special_number_b x) eqn:Hx; simpl.
    - rewrite IH.
      replace (Z.pos (Pos.of_succ_nat (length (filter special_number_b xs))))
        with (Z.of_nat (S (length (filter special_number_b xs)))) by reflexivity.
      rewrite Nat2Z.inj_succ.
      destruct (Z.of_nat (length (filter special_number_b xs))) as [| p | p];
        simpl; try reflexivity; destruct p; reflexivity.
    - exact IH.
  }
  repeat (split_pure_spatial || split_pures);
    try dump_pre_spatial; try lia; try assumption; try reflexivity.
  unfold problem_146_spec.
  unfold special_filter_prefix in H7.
  destruct H7 as [[Hi0 Hile] Hnum].
  rewrite Hcount.
  rewrite Hnum.
  assert (Hi_eq: i = Zlength input_l) by lia.
  rewrite Hi_eq.
  rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
  reflexivity.
Qed. 
