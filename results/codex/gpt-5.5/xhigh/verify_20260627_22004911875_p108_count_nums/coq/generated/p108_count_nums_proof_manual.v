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
From SimpleC.EE.CAV.verify_20260627_22004911875_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)).
    lia.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)).
    lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_nums_prefix, count_nums_impl.
    split; [lia |].
    change (sublist 0 0 input_l) with (@nil Z).
    simpl. reflexivity.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - assert (Hrange : INT_MIN < Znth i input_l 0 <= INT_MAX) by (apply H5; lia).
    assert (Habs_bound : Zabs (Znth i input_l 0) <= INT_MAX).
    { rewrite Z.abs_neq by lia. lia. }
    repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold digit_scan_state.
    split; [lia |].
    exists 11%nat.
    repeat split; try lia.
    rewrite H. reflexivity.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_4 : p108_count_nums_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)) as Hrem_bound.
    pose proof (Z.quot_pos w 10 ltac:(lia) ltac:(lia)) as Hquot_nonneg.
    pose proof (Z.quot_rem w 10 ltac:(lia)) as Hquot_rem.
    repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold digit_scan_state in H15.
    destruct H15 as [Horig Hfuel].
    destruct Horig as [Horig_low Horig_high].
    destruct Hfuel as [fuel Hfuel].
    destruct Hfuel as [Hcur_bounds Hfuel].
    destruct Hcur_bounds as [Hcur_low Hcur_high].
    destruct Hfuel as [Hcur_pow Hfuel].
    destruct Hfuel as [Hsum_low Hfuel].
    destruct Hfuel as [Hsum_cur_high Hloop].
    destruct fuel as [| fuel'].
    { simpl in Hcur_pow. lia. }
    unfold digit_scan_state.
    split; [lia |].
    exists fuel'.
    repeat split; try lia.
    + apply Z.quot_lt_upper_bound; try lia.
      rewrite Nat2Z.inj_succ in Hcur_pow.
      rewrite Z.pow_succ_r in Hcur_pow by lia.
      exact Hcur_pow.
    + simpl in Hloop.
      destruct (w <? 10) eqn:Hwlt.
      * apply Z.ltb_lt in Hwlt. lia.
      * rewrite <- (Z.quot_div_nonneg w 10) in Hloop by lia.
        rewrite <- (Z.rem_mod_nonneg w 10) in Hloop by lia.
        exact Hloop.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_6_1 : p108_count_nums_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_nums_prefix in *.
    destruct H9 as [Hpref_bounds Hnum].
    split; [lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    assert (Hsumpos : Z.gtb (sum_digits (Znth i input_l 0)) 0 = true).
    { apply Z.gtb_lt.
      unfold sum_digits.
      destruct (Znth i input_l 0 >? 0) eqn:Hzpos.
      - lia.
      - rewrite Z.gtb_ltb in Hzpos.
        apply Z.ltb_ge in Hzpos. lia. }
    rewrite Hsumpos.
    rewrite app_length.
    simpl. lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_6_2 : p108_count_nums_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - assert (Hscan :
      signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 = sum - w).
    { unfold digit_scan_state in H16.
      destruct H16 as [Horig Hfuel].
      destruct Hfuel as [fuel Hfuel].
      destruct Hfuel as [Hcur_bounds Hfuel].
      destruct Hfuel as [Hcur_pow Hfuel].
      destruct Hfuel as [Hsum_low Hfuel].
      destruct Hfuel as [Hsum_cur_high Hloop].
      destruct fuel as [| fuel'].
      - simpl in Hloop. symmetry. exact Hloop.
      - simpl in Hloop.
        destruct (w <? 10) eqn:Hwlt.
        + symmetry. exact Hloop.
        + apply Z.ltb_ge in Hwlt. lia. }
    repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_nums_prefix in *.
    destruct H8 as [Hpref_bounds Hnum].
    split; [lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    assert (Hsumpos : Z.gtb (sum_digits (Znth i input_l 0)) 0 = true).
    { apply Z.gtb_lt.
      unfold sum_digits.
      destruct (Znth i input_l 0 >? 0) eqn:Hzpos.
      - lia.
      - rewrite Hscan. lia. }
    rewrite Hsumpos.
    rewrite app_length.
    simpl. lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_6_3 : p108_count_nums_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - assert (Hscan :
      signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 = sum - w).
    { unfold digit_scan_state in H16.
      destruct H16 as [Horig Hfuel].
      destruct Hfuel as [fuel Hfuel].
      destruct Hfuel as [Hcur_bounds Hfuel].
      destruct Hfuel as [Hcur_pow Hfuel].
      destruct Hfuel as [Hsum_low Hfuel].
      destruct Hfuel as [Hsum_cur_high Hloop].
      destruct fuel as [| fuel'].
      - simpl in Hloop. symmetry. exact Hloop.
      - simpl in Hloop.
        destruct (w <? 10) eqn:Hwlt.
        + symmetry. exact Hloop.
        + apply Z.ltb_ge in Hwlt. lia. }
    repeat split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_nums_prefix in *.
    destruct H8 as [Hpref_bounds Hnum].
    split; [lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite filter_app.
    simpl.
    assert (Hsumnonpos : Z.gtb (sum_digits (Znth i input_l 0)) 0 = false).
    { destruct (Z.gtb (sum_digits (Znth i input_l 0)) 0) eqn:Hgt; [| reflexivity].
      apply Z.gtb_lt in Hgt.
      unfold sum_digits in Hgt.
      destruct (Znth i input_l 0 >? 0) eqn:Hzpos.
      - rewrite Z.gtb_ltb in Hzpos.
        apply Z.ltb_lt in Hzpos. lia.
      - rewrite Hscan in Hgt. lia. }
    rewrite Hsumnonpos.
    rewrite app_length.
    simpl. lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_7 : p108_count_nums_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - assert (Hi : i = n_size_pre) by lia.
    repeat split_pures; dump_pre_spatial; try lia; try assumption.
    rewrite <- Hi. exact H8.
Qed. 

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_108_spec.
    unfold count_nums_prefix in H2.
    destruct H2 as [Hpref_bounds Hnum].
    rewrite Hnum.
    rewrite (sublist_self input_l n_size_pre) by lia.
    reflexivity.
Qed. 

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  pose proof (H4 i ltac:(lia)) as Hrange.
  split_pures; dump_pre_spatial; lia.
Qed. 
