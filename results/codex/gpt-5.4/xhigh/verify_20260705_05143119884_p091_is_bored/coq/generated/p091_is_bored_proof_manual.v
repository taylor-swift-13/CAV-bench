Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260705_05143119884_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p091_is_bored.
Local Open Scope sac.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (
      dump_pre_spatial;
      unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix;
      simpl;
      reflexivity
    ).
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_1 : p091_is_bored_entail_wit_2_1.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: (
      dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      subst sum isstart isi;
      unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H;
      unfold bored_add, bored_next_isstart, bored_next_isi, zbool, z_is_space, z_is_i, z_is_delim;
      simpl;
      lia
    ).
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_2 : p091_is_bored_entail_wit_2_2.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: (
      dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      subst sum isstart isi;
      unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H;
      unfold bored_add, bored_next_isstart, bored_next_isi, zbool, z_is_space, z_is_i, z_is_delim;
      simpl;
      lia
    ).
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_3 : p091_is_bored_entail_wit_2_3.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: (
      dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      subst sum isstart isi;
      unfold bored_sum_prefix, bored_isstart_prefix, bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H;
      unfold bored_add, bored_next_isstart, bored_next_isi, zbool, z_is_space, z_is_i, z_is_delim;
      simpl;
      lia
    ).
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_4 : p091_is_bored_entail_wit_2_4.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isi_prefix in H23;
      rewrite <- Hst in H23;
      simpl in H23;
      unfold bored_sum_prefix in H21;
      rewrite <- Hst in H21;
      simpl in H21;
      assert (Hiit : iit <> 1).
      { rewrite <- H23. exact H4. }
      rewrite H21;
      unfold bored_sum_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H2;
      unfold bored_add, zbool, z_is_space;
      simpl;
      destruct (Z.eqb iit 1) eqn:Heqb.
      * apply Z.eqb_eq in Heqb.
        exfalso; apply Hiit; exact Heqb.
      * lia.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isstart_prefix in H22;
      rewrite <- Hst in H22;
      simpl in H22;
      rewrite H22;
      unfold bored_isstart_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H2;
      unfold bored_next_isstart, z_is_delim, z_is_space;
      simpl;
      reflexivity.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H2;
      unfold bored_next_isi, zbool, z_is_i;
      simpl;
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_5 : p091_is_bored_entail_wit_2_5.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isi_prefix in H23;
      rewrite <- Hst in H23;
      simpl in H23;
      unfold bored_sum_prefix in H21;
      rewrite <- Hst in H21;
      simpl in H21;
      assert (Hiit : iit = 1) by lia.
      rewrite H21;
      unfold bored_sum_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H5;
      unfold bored_add, zbool, z_is_space;
      simpl;
      destruct (Z.eqb iit 1) eqn:Heqb.
      * lia.
      * apply Z.eqb_neq in Heqb.
        rewrite Hiit in Heqb.
        contradiction.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isstart_prefix in H22;
      rewrite <- Hst in H22;
      simpl in H22;
      rewrite H22;
      unfold bored_isstart_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H5;
      unfold bored_next_isstart, z_is_delim, z_is_space;
      simpl;
      reflexivity.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      unfold bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite H5;
      unfold bored_next_isi, zbool, z_is_i;
      simpl;
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_6 : p091_is_bored_entail_wit_2_6.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hsum : sum = bored_sum_prefix i l) by assumption;
      assert (Hneq32 : Znth i l 0 <> 32) by assumption;
      rewrite Hsum;
      unfold bored_sum_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      unfold bored_add, zbool, z_is_space;
      simpl;
      destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32.
      * apply Z.eqb_eq in Heq32.
        contradiction.
      * simpl.
        lia.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hneq46 : Znth i l 0 <> 46) by assumption;
      assert (Hneq63 : Znth i l 0 <> 63) by assumption;
      assert (Hneq33 : Znth i l 0 <> 33) by assumption;
      assert (Hneq32 : Znth i l 0 <> 32) by assumption;
      assert (Hneq46b : (Znth i l 0 =? 46)%Z = false) by (apply Z.eqb_neq; exact Hneq46);
      assert (Hneq63b : (Znth i l 0 =? 63)%Z = false) by (apply Z.eqb_neq; exact Hneq63);
      assert (Hneq33b : (Znth i l 0 =? 33)%Z = false) by (apply Z.eqb_neq; exact Hneq33);
      assert (Hneq32b : (Znth i l 0 =? 32)%Z = false) by (apply Z.eqb_neq; exact Hneq32);
      unfold bored_isstart_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      unfold bored_next_isstart, z_is_delim, z_is_space;
      simpl;
      rewrite Hneq46b, Hneq63b, Hneq33b, Hneq32b;
      simpl;
      reflexivity.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hneq73 : Znth i l 0 <> 73) by assumption;
      assert (Hneq73b : (Znth i l 0 =? 73)%Z = false) by (apply Z.eqb_neq; exact Hneq73);
      unfold bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      unfold bored_next_isi, zbool, z_is_i;
      simpl;
      rewrite Hneq73b;
      simpl;
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_7 : p091_is_bored_entail_wit_2_7.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hsum : sum = bored_sum_prefix i l) by assumption;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      rewrite Hsum;
      unfold bored_sum_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_add, zbool, z_is_space;
      simpl;
      lia.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      unfold bored_isstart_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_next_isstart, z_is_delim, z_is_space;
      simpl;
      reflexivity.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hisstart : isstart = bored_isstart_prefix i l) by assumption;
      assert (Hneq1 : isstart <> 1) by assumption;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      unfold bored_isstart_prefix in Hisstart;
      rewrite <- Hst in Hisstart;
      simpl in Hisstart;
      assert (Hstt : stt <> 1) by (rewrite <- Hisstart; exact Hneq1);
      unfold bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_next_isi, zbool, z_is_i;
      simpl;
      destruct (Z.eqb stt 1) eqn:Heqstt.
      * apply Z.eqb_eq in Heqstt.
        contradiction.
      * simpl.
        reflexivity.
Qed.

Lemma proof_of_p091_is_bored_entail_wit_2_8 : p091_is_bored_entail_wit_2_8.
Proof.
  pre_process.
  repeat match goal with
  | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ =>
      rewrite app_Znth1 in H by lia
  | H : Znth i (app l (cons 0 nil)) 0 <> _ |- _ =>
      rewrite app_Znth1 in H by lia
  end.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hsum : sum = bored_sum_prefix i l) by assumption;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      rewrite Hsum;
      unfold bored_sum_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_add, zbool, z_is_space;
      simpl;
      lia.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      unfold bored_isstart_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_next_isstart, z_is_delim, z_is_space;
      simpl;
      reflexivity.
    + dump_pre_spatial;
      remember (bored_state_after_nat (Z.to_nat i) l) as st eqn:Hst;
      destruct st as [[s stt] iit];
      simpl in *;
      assert (Hisstart : isstart = bored_isstart_prefix i l) by assumption;
      assert (Hstart1 : isstart = 1) by assumption;
      assert (Heq73 : Znth i l 0 = 73) by assumption;
      unfold bored_isstart_prefix in Hisstart;
      rewrite <- Hst in Hisstart;
      simpl in Hisstart;
      assert (Hstt : stt = 1) by (rewrite Hisstart in Hstart1; exact Hstart1);
      unfold bored_isi_prefix;
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia);
      simpl;
      rewrite <- Hst;
      rewrite Z2Nat.id by lia;
      rewrite Heq73;
      unfold bored_next_isi, zbool, z_is_i;
      simpl;
      rewrite Hstt;
      simpl;
      reflexivity.
Qed.

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      assert (Hsum : sum = bored_sum_prefix len l) by assumption.
      assert (Hprefix_stable :
        forall n l x,
          Z.of_nat n <= Zlength l ->
          bored_state_after_nat n (l ++ x :: nil) = bored_state_after_nat n l).
      {
        induction n as [| n IH]; intros l0 x Hlen.
        - reflexivity.
        - simpl.
          rewrite IH by lia.
          destruct (bored_state_after_nat n l0) as [[s stt] iit].
          simpl.
          rewrite app_Znth1 by lia.
          reflexivity.
      }
      assert (Hlist_snoc :
        forall l st x,
          bored_state_list (l ++ x :: nil) st =
          bored_step_z_state (bored_state_list l st) x).
      {
        intros l0.
        induction l0 as [| a l0 IH]; intros st x.
        - reflexivity.
        - simpl.
          rewrite IH.
          reflexivity.
      }
      assert (Hfull :
        forall l, bored_state_after_nat (length l) l = bored_state_list l (0, 1, 0)).
      {
        intro l0.
        induction l0 using rev_ind.
        - reflexivity.
        - rewrite length_app.
          simpl.
          replace (length l0 + 1)%nat with (S (length l0)) by lia.
          simpl.
          rewrite (Hprefix_stable (length l0) l0 x) by (rewrite Zlength_correct; lia).
          rewrite IHl0.
          rewrite (Hlist_snoc l0 (0, 1, 0) x).
          unfold bored_step_z_state.
          rewrite app_Znth2 by (rewrite Zlength_correct; lia).
          rewrite Zlength_correct.
          replace (Z.of_nat (length l0) - Z.of_nat (length l0)) with 0 by lia.
          simpl.
          reflexivity.
      }
      assert (Hlen_nat : Z.to_nat len = length l).
      {
        assert (HZlen : Zlength l = len) by assumption.
        apply Nat2Z.inj.
        rewrite Z2Nat.id by lia.
        rewrite <- HZlen.
        rewrite Zlength_correct.
        reflexivity.
      }
      rewrite Hsum.
      unfold problem_91_spec, bored_sum_prefix.
      rewrite Hlen_nat.
      destruct (bored_state_list l (0, 1, 0)) as [[s stt] iit] eqn:Hstate.
      simpl.
      pose proof (Hfull l) as Hfull_l.
      rewrite Hstate in Hfull_l.
      rewrite Hfull_l.
      reflexivity.
Qed.
