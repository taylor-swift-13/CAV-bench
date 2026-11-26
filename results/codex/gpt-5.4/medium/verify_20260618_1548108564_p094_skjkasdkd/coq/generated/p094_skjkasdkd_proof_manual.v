Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_1548108564_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p094_skjkasdkd.

Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_p094_skjkasdkd_safety_wit_6 : p094_skjkasdkd_safety_wit_6.
Proof.
  pre_process.
  match goal with
  | Hps : prime_scan_state _ _ _ |- _ => unfold prime_scan_state in Hps
  end.
  split_pures.
  - dump_pre_spatial. left. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_7 : p094_skjkasdkd_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | Hps : prime_scan_state _ _ _ |- _ => unfold prime_scan_state in Hps
  end.
  split_pures.
  - dump_pre_spatial. left. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  match goal with
  | Hps : prime_scan_state _ _ _ |- _ => unfold prime_scan_state in Hps
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_11 : p094_skjkasdkd_safety_wit_11.
Proof.
  pre_process.
  match goal with
  | Hps : prime_scan_state _ _ _ |- _ => unfold prime_scan_state in Hps
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_safety_wit_18 : p094_skjkasdkd_safety_wit_18.
Proof.
  pre_process.
  match goal with
  | Hds : digit_sum_state _ _ _ |- _ =>
      unfold digit_sum_state in Hds;
      destruct Hds as (_ & fuel & Hcur & Hsum & _ & Hbound & _)
  end.
  destruct fuel as [| fuel].
  - lia.
  - simpl in Hbound.
    destruct (Z.leb_spec0 largest 0); [lia|].
    assert (0 <= largest mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_1 : p094_skjkasdkd_entail_wit_1.
Proof.
  pre_process.
  Exists nil, lv.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold largest_prime_prefix.
      repeat split; try lia.
      left; split; [lia|].
      intros k Hk. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_2 : p094_skjkasdkd_entail_wit_2.
Proof.
  pre_process.
  assert (Hrange : 0 <= Znth i lv 0 <= INT_MAX).
  {
    unfold list_nonneg_int_range in H3.
    specialize (H3 i).
    assert (0 <= i < Zlength lv) by (rewrite <- H2; lia).
    apply H3; lia.
  }
  Exists l1_2, l2_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold prime_scan_state.
      repeat split; try lia.
      * intros _. lia.
      * intros Hc. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_1 : p094_skjkasdkd_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hj_le_x : j <= x).
  {
    destruct (Z_le_gt_dec j x); [lia|].
    assert (x / j = 0) by (apply Z.div_small; lia).
    lia.
  }
  assert (Hj_lt_x : j < x).
  {
    destruct (Z_lt_ge_dec j x); [lia|].
    assert (j = x) by lia.
    subst j.
    assert (x / x = 1) by (apply Z.div_same; lia).
    lia.
  }
  Exists l1_2, l2_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - match goal with
    | Hps : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hps;
        destruct Hps as (Hx & Hj & Hp & _ & _)
    end.
    split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      repeat split; try lia.
      * intros _. lia.
      * intros _. exists j. lia.
Qed.

Lemma proof_of_p094_skjkasdkd_entail_wit_3_2 : p094_skjkasdkd_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hj_le_x : j <= x).
  {
    destruct (Z_le_gt_dec j x); [lia|].
    assert (x / j = 0) by (apply Z.div_small; lia).
    lia.
  }
  Exists l1_2, l2_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - match goal with
    | Hps : prime_scan_state _ _ _ |- _ =>
        unfold prime_scan_state in Hps;
        destruct Hps as (Hx & Hj & Hp & Hkeep & Hzero)
    end.
    split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      repeat split; try lia.
      * intros Hnz d Hd.
        destruct (Z_lt_ge_dec d j).
        -- apply Hkeep; lia.
        -- assert (d = j) by lia. subst d. exact H.
      * intros Hz.
        specialize (Hzero Hz) as [d [Hd1 [Hd2 Hd3]]].
        exists d. lia.
Qed.
