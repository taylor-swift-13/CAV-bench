Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
From SimpleC.EE.CAV.verify_20260630_06212521113_p066_digitSum Require Import p066_digitSum_goal.
Require Import string_bridge.
Require Import p066_digitSum.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process_default.
  split_pures.
  - dump_pre_spatial.
    subst sum.
    assert (Hlen : i < Zlength l). { rewrite H4. exact H1. }
    pose proof (H7 i H2 Hlen) as [Hrange Hsum_bound].
    destruct Hsum_bound as [_ Hsum_bound'].
    assert (Znth i (l ++ 0 :: nil) 0 = Znth i l 0) as Hznth.
    { unfold Znth. rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct. rewrite H4. exact H1. }
    rewrite Hznth. exact Hsum_bound'.
  - dump_pre_spatial.
    subst sum.
    assert (Hlen : i < Zlength l). { rewrite H4. exact H1. }
    pose proof (H7 i H2 Hlen) as [Hrange Hsum_bound].
    destruct Hsum_bound as [Hsum_bound' _].
    assert (Znth i (l ++ 0 :: nil) 0 = Znth i l 0) as Hznth.
    { unfold Znth. rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct. rewrite H4. exact H1. }
    rewrite Hznth. exact Hsum_bound'.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process_default.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_upper_upto.
      rewrite Z2Nat.inj_0.
      simpl. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst sum.
      assert (Hznth_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
      { unfold Znth. rewrite app_nth1.
        - reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. rewrite H4. exact H1. }
      rewrite Hznth_eq.
      assert (His_upper : is_upper (Znth i l 0) = true).
      { unfold is_upper.
        rewrite Hznth_eq in H, H0.
        lia. }
      unfold sum_upper_upto.
      change (i + 1) with (Z.succ i). rewrite Z2Nat.inj_succ by lia.
      assert (Hlen_nat : (Z.to_nat i < length l)%nat).
      { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct. rewrite H4. exact H1. }
      clear -Hlen_nat His_upper H2.
      remember (Z.to_nat i) as n.
      revert l Hlen_nat.
      induction n; intros l0 Hlen.
      - destruct l0; simpl; [inversion Hlen|].
        rewrite His_upper. lia.
      - destruct l0; simpl; [inversion Hlen|].
        apply Nat.succ_lt_mono in Hlen.
        rewrite IHn with (l0 := l0); auto.
        lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst sum.
      assert (Hznth_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
      { unfold Znth. rewrite app_nth1.
        - reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. rewrite H4. exact H1. }
      rewrite Hznth_eq.
      assert (His_upper : is_upper (Znth i l 0) = false).
      { unfold is_upper.
        rewrite Hznth_eq in H.
        apply andb_false_intro2. apply Z.leb_gt. assumption. }
      unfold sum_upper_upto.
      change (i + 1) with (Z.succ i). rewrite Z2Nat.inj_succ by lia.
      assert (Hlen_nat : (Z.to_nat i < length l)%nat).
      { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct. rewrite H4. exact H1. }
      clear -Hlen_nat His_upper.
      remember (Z.to_nat i) as n.
      revert l Hlen_nat.
      induction n; intros l0 Hlen.
      - destruct l0; simpl; [inversion Hlen|].
        rewrite His_upper. lia.
      - destruct l0; simpl; [inversion Hlen|].
        apply Nat.succ_lt_mono in Hlen.
        rewrite IHn with (l0 := l0); auto.
        lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst sum.
      assert (Hznth_eq : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
      { unfold Znth. rewrite app_nth1.
        - reflexivity.
        - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
          rewrite <- Zlength_correct. rewrite H4. exact H1. }
      rewrite Hznth_eq.
      assert (His_upper : is_upper (Znth i l 0) = false).
      { unfold is_upper.
        rewrite Hznth_eq in H.
        apply andb_false_intro1. apply Z.leb_gt. assumption. }
      unfold sum_upper_upto.
      change (i + 1) with (Z.succ i). rewrite Z2Nat.inj_succ by lia.
      assert (Hlen_nat : (Z.to_nat i < length l)%nat).
      { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct. rewrite H4. exact H1. }
      clear -Hlen_nat His_upper.
      remember (Z.to_nat i) as n.
      revert l Hlen_nat.
      induction n; intros l0 Hlen.
      - destruct l0; simpl; [inversion Hlen|].
        rewrite His_upper. lia.
      - destruct l0; simpl; [inversion Hlen|].
        apply Nat.succ_lt_mono in Hlen.
        rewrite IHn with (l0 := l0); auto.
        lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process_default.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (i = len) by lia. subst i. assumption.
    + dump_pre_spatial.
      assert (i = len) by lia. subst i.
      unfold problem_66_spec.
      unfold sum_upper_upto.
      rewrite Z2Nat.id by lia.
      rewrite Zlength_correct in H3.
      rewrite H3.
      apply firstn_all.
Qed.
