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
From SimpleC.EE.CAV.verify_20260616_20081422949_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_len : i < Zlength l).
    { match goal with
      | Hlen : Zlength (l ++ _ :: nil) = len + 1 |- _ =>
          rewrite Zlength_app in Hlen;
          rewrite Zlength_cons, Zlength_nil in Hlen;
          lia
      end. }
    assert (Hdigit_safe : fruit_digit_update_safe i l).
    { unfold fruit_state_safe in H10.
      destruct H10 as [_ Hstep].
      apply Hstep.
      lia. }
    unfold fruit_digit_update_safe in Hdigit_safe.
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 in H1 by lia.
    rewrite app_Znth1 by lia.
    rewrite H14 in H.
    rewrite H14.
    assert (His_digit : is_digit (Znth i l 0)).
    { unfold is_digit.
      lia. }
    specialize (Hdigit_safe His_digit).
    destruct Hdigit_safe as [Hneg | [Hcur_lo Hcur_hi]].
    + lia.
    + unfold int_cur_mul10_bound in *.
      lia.
  - dump_pre_spatial.
    assert (Hi_len : i < Zlength l).
    { match goal with
      | Hlen : Zlength (l ++ _ :: nil) = len + 1 |- _ =>
          rewrite Zlength_app in Hlen;
          rewrite Zlength_cons, Zlength_nil in Hlen;
          lia
      end. }
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 in H1 by lia.
    rewrite app_Znth1 by lia.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_len : i < Zlength l).
    { match goal with
      | Hlen : Zlength (l ++ _ :: nil) = len + 1 |- _ =>
          rewrite Zlength_app in Hlen;
          rewrite Zlength_cons, Zlength_nil in Hlen;
          lia
      end. }
    assert (Hdigit_safe : fruit_digit_update_safe i l).
    { unfold fruit_state_safe in H10.
      destruct H10 as [_ Hstep].
      apply Hstep.
      lia. }
    unfold fruit_digit_update_safe in Hdigit_safe.
    rewrite app_Znth1 in H0 by lia.
    rewrite app_Znth1 in H1 by lia.
    rewrite H14 in H.
    assert (His_digit : is_digit (Znth i l 0)).
    { unfold is_digit.
      lia. }
    specialize (Hdigit_safe His_digit).
    destruct Hdigit_safe as [Hneg | [Hcur_lo Hcur_hi]].
    + lia.
    + unfold int_cur_mul10_bound in *.
      lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H17.
      rewrite Zlength_cons, Zlength_nil in H17.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H13, H14, H15.
    assert (Hf1 : fruit_final_num1 l = cur).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H15, <- H13.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg.
          destruct (Z.ltb cur 0) eqn:Hcur_neg.
          * apply Z.ltb_lt in Hcur_neg.
            lia.
          * reflexivity.
        + apply Z.ltb_ge in Hnum1_neg.
          lia.
      - apply Z.leb_gt in Hcur_nonneg.
        lia. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H15, <- H14, <- H13.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg.
            lia.
          * reflexivity.
        + apply Z.ltb_ge in Hnum1_neg.
          lia.
      - apply Z.leb_gt in Hcur_nonneg.
        lia. }
    destruct H12 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - cur - num2) in Hout.
    2:{ unfold fruit_output.
        rewrite Hf1, Hf2.
        lia. }
    destruct Hout as [_ Hout_hi].
    exact Hout_hi.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H17.
      rewrite Zlength_cons, Zlength_nil in H17.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H13, H14, H15.
    assert (Hf1 : fruit_final_num1 l = cur).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H15, <- H13.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg.
          destruct (Z.ltb cur 0) eqn:Hcur_neg.
          * apply Z.ltb_lt in Hcur_neg.
            lia.
          * reflexivity.
        + apply Z.ltb_ge in Hnum1_neg.
          lia.
      - apply Z.leb_gt in Hcur_nonneg.
        lia. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H15, <- H14, <- H13.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg.
            lia.
          * reflexivity.
        + apply Z.ltb_ge in Hnum1_neg.
          lia.
      - apply Z.leb_gt in Hcur_nonneg.
        lia. }
    destruct H12 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - cur - num2) in Hout.
    2:{ unfold fruit_output.
        rewrite Hf1, Hf2.
        lia. }
    destruct Hout as [Hout_lo _].
    exact Hout_lo.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { match goal with
      | Hlen : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app in Hlen;
          rewrite Zlength_cons, Zlength_nil in Hlen;
          lia
      end. }
    assert (Hi : i = len) by lia.
    subst i.
    match goal with
    | Heq1 : num1 = fruit_num1_prefix len l,
      Heq2 : num2 = fruit_num2_prefix len l,
      Heq3 : cur = fruit_cur_prefix len l |- _ =>
        rewrite <- HZlen in Heq1, Heq2, Heq3
    end.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Heq1 : num1 = fruit_num1_prefix (Zlength l) l,
        Heq3 : cur = fruit_cur_prefix (Zlength l) l |- _ =>
          rewrite <- Heq3, <- Heq1
      end.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg; lia.
        + destruct (Z.ltb num1 0) eqn:Hnum1_neg'; [apply Z.ltb_lt in Hnum1_neg'; lia|reflexivity].
      - apply Z.leb_gt in Hcur_nonneg; lia. }
    assert (Hf2 : fruit_final_num2 l = cur).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Heq1 : num1 = fruit_num1_prefix (Zlength l) l,
        Heq2 : num2 = fruit_num2_prefix (Zlength l) l,
        Heq3 : cur = fruit_cur_prefix (Zlength l) l |- _ =>
          rewrite <- Heq3, <- Heq2, <- Heq1
      end.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg; lia.
        + apply Z.ltb_ge in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg.
            destruct (Z.ltb cur 0) eqn:Hcur_neg.
            { apply Z.ltb_lt in Hcur_neg; lia. }
            { reflexivity. }
          * apply Z.ltb_ge in Hnum2_neg; lia.
      - apply Z.leb_gt in Hcur_nonneg; lia. }
    match goal with
    | Hout : fruit_output_safe l total_pre |- _ =>
        destruct Hout as [_ Hout];
        replace (fruit_output l total_pre) with (total_pre - num1 - cur) in Hout;
        [destruct Hout as [_ Hhi]; exact Hhi|]
    end.
    unfold fruit_output.
    rewrite Hf1, Hf2.
    lia.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { match goal with
      | Hlen : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          rewrite Zlength_app in Hlen;
          rewrite Zlength_cons, Zlength_nil in Hlen;
          lia
      end. }
    assert (Hi : i = len) by lia.
    subst i.
    match goal with
    | Heq1 : num1 = fruit_num1_prefix len l,
      Heq2 : num2 = fruit_num2_prefix len l,
      Heq3 : cur = fruit_cur_prefix len l |- _ =>
        rewrite <- HZlen in Heq1, Heq2, Heq3
    end.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      match goal with
      | Heq1 : num1 = fruit_num1_prefix (Zlength l) l,
        Heq3 : cur = fruit_cur_prefix (Zlength l) l |- _ =>
          rewrite <- Heq3, <- Heq1
      end.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg; lia.
        + destruct (Z.ltb num1 0) eqn:Hnum1_neg'; [apply Z.ltb_lt in Hnum1_neg'; lia|reflexivity].
      - apply Z.leb_gt in Hcur_nonneg; lia. }
    assert (Hf2 : fruit_final_num2 l = cur).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      match goal with
      | Heq1 : num1 = fruit_num1_prefix (Zlength l) l,
        Heq2 : num2 = fruit_num2_prefix (Zlength l) l,
        Heq3 : cur = fruit_cur_prefix (Zlength l) l |- _ =>
          rewrite <- Heq3, <- Heq2, <- Heq1
      end.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg; lia.
        + apply Z.ltb_ge in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg.
            destruct (Z.ltb cur 0) eqn:Hcur_neg.
            { apply Z.ltb_lt in Hcur_neg; lia. }
            { reflexivity. }
          * apply Z.ltb_ge in Hnum2_neg; lia.
      - apply Z.leb_gt in Hcur_nonneg; lia. }
    match goal with
    | Hout : fruit_output_safe l total_pre |- _ =>
        destruct Hout as [_ Hout];
        replace (fruit_output l total_pre) with (total_pre - num1 - cur) in Hout;
        [destruct Hout as [Hlo _]; exact Hlo|]
    end.
    unfold fruit_output.
    rewrite Hf1, Hf2.
    lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H18.
      rewrite Zlength_cons, Zlength_nil in H18.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H14, H15, H16.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H16, <- H14.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + rewrite Hnum1_neg. reflexivity.
      - apply Z.leb_gt in Hcur_nonneg. lia. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H16, <- H15, <- H14.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + apply Z.ltb_ge in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg. lia.
          * rewrite Hnum2_neg. reflexivity.
      - apply Z.leb_gt in Hcur_nonneg. lia. }
    destruct H13 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - num1 - num2) in Hout.
    2:{ unfold fruit_output; rewrite Hf1, Hf2; lia. }
    destruct Hout as [_ Hhi].
    exact Hhi.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H18.
      rewrite Zlength_cons, Zlength_nil in H18.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H14, H15, H16.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H16, <- H14.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + rewrite Hnum1_neg. reflexivity.
      - apply Z.leb_gt in Hcur_nonneg. lia. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H16, <- H15, <- H14.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + apply Z.ltb_ge in Hnum1_neg.
          destruct (Z.ltb num2 0) eqn:Hnum2_neg.
          * apply Z.ltb_lt in Hnum2_neg. lia.
          * rewrite Hnum2_neg. reflexivity.
      - apply Z.leb_gt in Hcur_nonneg. lia. }
    destruct H13 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - num1 - num2) in Hout.
    2:{ unfold fruit_output; rewrite Hf1, Hf2; lia. }
    destruct Hout as [Hlo _].
    exact Hlo.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (len + 1) (app l (cons 0 nil))).
  Intros.
  split_pures.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H16.
      rewrite Zlength_cons, Zlength_nil in H16.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H12, H13, H14.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H14, <- H12.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg. lia.
      - apply Z.leb_gt in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + rewrite Hnum1_neg. reflexivity. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H14, <- H13, <- H12.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg. lia.
      - apply Z.leb_gt in Hcur_nonneg.
        destruct (Z.ltb num2 0) eqn:Hnum2_neg.
        + apply Z.ltb_lt in Hnum2_neg. lia.
        + rewrite Hnum2_neg. reflexivity. }
    destruct H11 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - num1 - num2) in Hout.
    2:{ unfold fruit_output; rewrite Hf1, Hf2; lia. }
    destruct Hout as [_ Hhi].
    exact Hhi.
  - dump_pre_spatial.
    assert (HZlen : Zlength l = len).
    { rewrite Zlength_app in H16.
      rewrite Zlength_cons, Zlength_nil in H16.
      lia. }
    assert (Hi : i = len) by lia.
    subst i.
    rewrite <- HZlen in H12, H13, H14.
    assert (Hf1 : fruit_final_num1 l = num1).
    { unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
      rewrite <- H14, <- H12.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg. lia.
      - apply Z.leb_gt in Hcur_nonneg.
        destruct (Z.ltb num1 0) eqn:Hnum1_neg.
        + apply Z.ltb_lt in Hnum1_neg. lia.
        + rewrite Hnum1_neg. reflexivity. }
    assert (Hf2 : fruit_final_num2 l = num2).
    { unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
      rewrite <- H14, <- H13, <- H12.
      destruct (Z.leb 0 cur) eqn:Hcur_nonneg.
      - apply Z.leb_le in Hcur_nonneg. lia.
      - apply Z.leb_gt in Hcur_nonneg.
        destruct (Z.ltb num2 0) eqn:Hnum2_neg.
        + apply Z.ltb_lt in Hnum2_neg. lia.
        + rewrite Hnum2_neg. reflexivity. }
    destruct H11 as [_ Hout].
    replace (fruit_output l total_pre) with (total_pre - num1 - num2) in Hout.
    2:{ unfold fruit_output; rewrite Hf1, Hf2; lia. }
    destruct Hout as [Hlo _].
    exact Hlo.
Qed.
