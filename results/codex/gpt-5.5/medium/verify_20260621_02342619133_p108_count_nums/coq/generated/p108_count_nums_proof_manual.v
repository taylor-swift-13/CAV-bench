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
From SimpleC.EE.CAV.verify_20260621_02342619133_p108_count_nums Require Import p108_count_nums_goal.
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
  split_pures; dump_pre_spatial.
  - unfold digit_scan_state in H11.
    destruct H11 as [_ [fuel [Hw_nonneg [_ [Hsum_nonneg [Hsum_w_le _]]]]]].
    pose proof (Z.rem_le w 10 ltac:(lia) ltac:(lia)) as Hrem_le.
    eapply Z.le_trans.
    + apply Z.add_le_mono_l. exact Hrem_le.
    + exact Hsum_w_le.
  - unfold digit_scan_state in H11.
    destruct H11 as [_ [fuel [_ [_ [Hsum_nonneg _]]]]].
    pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - unfold digit_scan_state in H11.
    destruct H11 as [_ [fuel [Hw_nonneg [_ [Hsum_nonneg [Hsum_w_le _]]]]]].
    lia.
  - unfold digit_scan_state in H11.
    destruct H11 as [_ [fuel [Hw_nonneg [_ [Hsum_nonneg _]]]]].
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_nums_prefix, count_nums_impl.
    split; [lia |].
    rewrite (Zsublist_nil input_l 0 0) by lia.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold digit_scan_state.
    subst retval.
    assert (Hrange : INT_MIN < Znth i input_l 0 <= INT_MAX).
    { apply H10. rewrite <- H4. lia. }
    split.
    { rewrite Z.abs_neq by lia. lia. }
    exists 11%nat.
    repeat split.
    + apply Z.abs_nonneg.
    + rewrite Z.abs_neq by lia. simpl. lia.
    + lia.
    + lia.
    + rewrite Z.abs_neq by lia. lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold digit_scan_state in *.
    destruct H11 as [Horig [fuel [Hw_nonneg [Hw_lt [Hsum_nonneg [Hsum_w_le Hloop]]]]]].
    destruct fuel as [|fuel'].
    { simpl in Hw_lt. lia. }
    split; [exact Horig |].
    exists fuel'.
    simpl in Hloop.
    destruct (w <? 10) eqn:Hw_ltb.
    { apply Z.ltb_lt in Hw_ltb. lia. }
    assert (Hrem : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (Hrem_mod : w % 10 = w mod 10).
    { apply Z.rem_mod_nonneg; lia. }
    assert (Hquot_div : w ÷ 10 = w / 10).
    { apply Z.quot_div_nonneg; lia. }
    assert (Hdiv_nonneg : 0 <= w / 10) by (apply Z.div_pos; lia).
    assert (Hdiv_le : w / 10 <= w) by (apply Z.div_le_upper_bound; lia).
    assert (Hpow_pos : 0 < 10 ^ Z.of_nat fuel') by (apply Z.pow_pos_nonneg; lia).
    assert (Hdiv_lt : w / 10 < 10 ^ Z.of_nat fuel').
    { apply Z.div_lt_upper_bound; try lia.
      rewrite Nat2Z.inj_succ in Hw_lt.
      change (Z.succ (Z.of_nat fuel')) with (Z.of_nat fuel' + 1) in Hw_lt.
      rewrite Z.pow_add_r in Hw_lt by lia.
      simpl in Hw_lt.
      lia. }
    repeat split; try lia.
    + assert (Hqr_le : w % 10 + w ÷ 10 <= w).
      { rewrite Hquot_div, Hrem_mod.
        pose proof (Z.div_mod w 10 ltac:(lia)).
        pose proof (Z.mod_pos_bound w 10 ltac:(lia)).
        nia. }
      lia.
    + rewrite Hquot_div, Hrem_mod.
      exact Hloop.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_1 : p108_count_nums_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | Hcp : count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hcp;
        destruct Hcp as [Hpref_rng Hnum]
    end.
    unfold count_nums_prefix.
    split; [rewrite <- H3; lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    assert (Hsub : sublist 0 (i + 1) input_l =
                   sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by (rewrite <- H3; lia).
      reflexivity. }
    rewrite Hsub.
    repeat rewrite filter_app.
    simpl.
    unfold sum_digits.
    destruct (Znth i input_l 0 >? 0) eqn:Hz_gt.
    2: { rewrite Z.gtb_ltb in Hz_gt. apply Z.ltb_ge in Hz_gt. lia. }
    simpl.
    rewrite length_app.
    simpl.
    rewrite Nat2Z.inj_add.
    simpl.
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_2 : p108_count_nums_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | Hcp : count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hcp;
        destruct Hcp as [Hpref_rng Hnum]
    end.
    unfold count_nums_prefix.
    split; [rewrite <- H3; lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    assert (Hscan : signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 = sum - w).
    { match goal with
      | Hds : digit_scan_state (Zabs (Znth i input_l 0)) w sum |- _ =>
          unfold digit_scan_state in Hds;
          destruct Hds as [_ [fuel [_ [_ [_ [_ Hloop]]]]]]
      end.
      rewrite <- Hloop.
      destruct fuel as [|fuel']; simpl; [reflexivity |].
      destruct (w <? 10) eqn:Hw_ltb.
      - reflexivity.
      - apply Z.ltb_ge in Hw_ltb. lia. }
    assert (Hsub : sublist 0 (i + 1) input_l =
                   sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by (rewrite <- H3; lia).
      reflexivity. }
    rewrite Hsub.
    repeat rewrite filter_app.
    simpl.
    unfold sum_digits.
    destruct (Znth i input_l 0 >? 0) eqn:Hz_gt.
    { apply Z.gtb_gt in Hz_gt. lia. }
    rewrite Hscan.
    destruct (sum - w >? 0) eqn:Hsd_gt.
    2: { rewrite Z.gtb_ltb in Hsd_gt. apply Z.ltb_ge in Hsd_gt. lia. }
    simpl.
    rewrite length_app.
    simpl.
    rewrite Nat2Z.inj_add.
    simpl.
    lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_4_3 : p108_count_nums_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with
    | Hcp : count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hcp;
        destruct Hcp as [Hpref_rng Hnum]
    end.
    unfold count_nums_prefix.
    split; [rewrite <- H3; lia |].
    rewrite Hnum.
    unfold count_nums_impl.
    assert (Hscan : signed_digit_loop 11 (Zabs (Znth i input_l 0)) 0 = sum - w).
    { match goal with
      | Hds : digit_scan_state (Zabs (Znth i input_l 0)) w sum |- _ =>
          unfold digit_scan_state in Hds;
          destruct Hds as [_ [fuel [_ [_ [_ [_ Hloop]]]]]]
      end.
      rewrite <- Hloop.
      destruct fuel as [|fuel']; simpl; [reflexivity |].
      destruct (w <? 10) eqn:Hw_ltb.
      - reflexivity.
      - apply Z.ltb_ge in Hw_ltb. lia. }
    assert (Hsub : sublist 0 (i + 1) input_l =
                   sublist 0 i input_l ++ Znth i input_l 0 :: nil).
    { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by (rewrite <- H3; lia).
      reflexivity. }
    rewrite Hsub.
    repeat rewrite filter_app.
    simpl.
    unfold sum_digits.
    destruct (Znth i input_l 0 >? 0) eqn:Hz_gt.
    { apply Z.gtb_gt in Hz_gt. lia. }
    rewrite Hscan.
    destruct (sum - w >? 0) eqn:Hsd_gt.
    { apply Z.gtb_gt in Hsd_gt. lia. }
    simpl.
    rewrite app_nil_r.
    reflexivity.
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures; dump_pre_spatial.
    unfold problem_108_spec.
    match goal with
    | Hcp : count_nums_prefix i input_l num |- _ =>
        unfold count_nums_prefix in Hcp;
        destruct Hcp as [Hpref_rng Hnum]
    end.
    rewrite Hnum.
    replace i with n_size_pre by lia.
    rewrite (sublist_self input_l n_size_pre) by exact H2.
    reflexivity.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - apply H9. rewrite <- H3. lia.
  - apply H9. rewrite <- H3. lia.
Qed.
