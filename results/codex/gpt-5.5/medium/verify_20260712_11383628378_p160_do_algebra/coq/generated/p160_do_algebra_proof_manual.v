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
From SimpleC.EE.CAV.verify_20260712_11383628378_p160_do_algebra Require Import p160_do_algebra_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
Require Import p160_do_algebra.

Import ListNotations.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope sac.

Ltac expose_addsub_safe Hsafe Hidx Hrange lo hi ops :=
  unfold eval_range_safe_160 in Hsafe;
  destruct (Z.to_nat ((hi - lo + 1)%Z)) as [| fuel] eqn:?Hfuel;
    simpl in Hsafe; [contradiction|];
  destruct Hsafe as [_ [_ [_ Hrange]]];
  destruct ((lo =? hi)%Z) eqn:?Hlh;
    [apply Z.eqb_eq in Hlh; lia|];
  let Hgeb := fresh "Hgeb" in
  assert (Hgeb : ((find_addsub_prefix_160 ops lo hi >=? 0)%Z) = true)
    by (rewrite <- Hidx; apply Z.geb_le; lia);
  rewrite Hgeb in Hrange;
  destruct Hrange as [_ [_ Hrange]].

Ltac derive_addsub_hit Hidx Hneq ix lo hi ops Hhit :=
  assert (Hhit : is_addsub_code_160 (Znth ix ops 0) = true);
  [ unfold find_addsub_prefix_160 in Hidx;
    set (n := Z.to_nat ((hi - lo)%Z)) in Hidx;
    induction n as [| n IH]; simpl in Hidx;
    [ subst; contradiction
    | destruct (is_addsub_code_160 (Znth (lo + Z.of_nat n) ops 0)) eqn:Hcur;
      [ inversion Hidx; subst; exact Hcur
      | eapply IH; eauto ] ]
  | idtac ].

Ltac expose_muldiv_safe Hsafe Hadd Hidx Hrange lo hi ops :=
  unfold eval_range_safe_160 in Hsafe;
  destruct (Z.to_nat ((hi - lo + 1)%Z)) as [| fuel] eqn:?Hfuel;
    simpl in Hsafe; [contradiction|];
  destruct Hsafe as [_ [_ [_ Hrange]]];
  destruct ((lo =? hi)%Z) eqn:?Hlh;
    [apply Z.eqb_eq in Hlh; lia|];
  let Haddb := fresh "Haddb" in
  assert (Haddb : ((find_addsub_prefix_160 ops lo hi >=? 0)%Z) = false)
    by (rewrite Hadd; reflexivity);
  rewrite Haddb in Hrange;
  let Hmulb := fresh "Hmulb" in
  assert (Hmulb : ((find_muldiv_prefix_160 ops lo hi >=? 0)%Z) = true)
    by (rewrite <- Hidx; apply Z.geb_le; lia);
  rewrite Hmulb in Hrange;
  destruct Hrange as [_ [_ [Hdiv0 [Hdivmin Hrange]]]].

Ltac derive_muldiv_hit Hidx Hneq ix lo hi ops Hhit :=
  assert (Hhit : is_muldiv_code_160 (Znth ix ops 0) = true);
  [ unfold find_muldiv_prefix_160 in Hidx;
    set (n := Z.to_nat ((hi - lo)%Z)) in Hidx;
    induction n as [| n IH]; simpl in Hidx;
    [ subst; contradiction
    | destruct (is_muldiv_code_160 (Znth (lo + Z.of_nat n) ops 0)) eqn:Hcur;
      [ inversion Hidx; subst; exact Hcur
      | eapply IH; eauto ] ]
  | idtac ].

Ltac derive_muldiv_op3 Hidx Hneq Hopnot2 ix lo hi ops Hop3 :=
  let Hmuldiv := fresh "Hmuldiv" in
  derive_muldiv_hit Hidx Hneq ix lo hi ops Hmuldiv;
  assert (Hop3 : Znth ix ops 0 = 3);
  [ unfold is_muldiv_code_160 in Hmuldiv;
    destruct ((Znth ix ops 0 =? 2)%Z) eqn:Hz2;
    [ apply Z.eqb_eq in Hz2; contradiction
    | destruct ((Znth ix ops 0 =? 3)%Z) eqn:Hz3;
      [ apply Z.eqb_eq in Hz3; exact Hz3
      | discriminate ] ]
  | idtac ].

Ltac derive_pow_hit Hidx Hneq ix lo hi ops Hhit :=
  assert (Hhit : is_pow_code_160 (Znth ix ops 0) = true);
  [ unfold find_pow_left_prefix_160 in Hidx;
    let Hall := fresh "Hall" in
    assert (Hall : forall j n,
      j = find_pow_left_prefix_nat_160 n ops lo ->
      j <> -1 ->
      is_pow_code_160 (Znth j ops 0) = true);
    [ intros j n;
      revert j;
      induction n as [| n IH]; intros j Hj Hjne; simpl in Hj;
      [ subst; contradiction
      | remember (find_pow_left_prefix_nat_160 n ops lo) as prev eqn:Hprev;
        destruct ((prev =? -1)%Z) eqn:Hprevneg;
        [ destruct (is_pow_code_160 (Znth (lo + Z.of_nat n) ops 0)) eqn:Hcur;
          [ inversion Hj; subst; exact Hcur
          | subst; contradiction ]
        | apply IH;
          [ first [ exact Hj | rewrite <- Hprev in Hj; exact Hj | rewrite Hprev in Hj; exact Hj ]
          | apply Z.eqb_neq in Hprevneg; congruence ] ] ]
    | eapply Hall; eauto ]
  | idtac ].

Ltac step_find_addsub_at ix lo :=
  unfold find_addsub_prefix_160 in *;
  replace (Z.to_nat ((ix + 1 - lo)%Z))
    with (S (Z.to_nat ((ix - lo)%Z))) by
      (replace (ix + 1 - lo)%Z with (Z.succ (ix - lo)) by lia;
       rewrite Z2Nat.inj_succ by lia; reflexivity);
  simpl;
  replace (lo + Z.of_nat (Z.to_nat (ix - lo)))%Z with ix by
    (rewrite Z2Nat.id by lia; lia).

Ltac step_find_muldiv_at ix lo :=
  unfold find_muldiv_prefix_160 in *;
  replace (Z.to_nat ((ix + 1 - lo)%Z))
    with (S (Z.to_nat ((ix - lo)%Z))) by
      (replace (ix + 1 - lo)%Z with (Z.succ (ix - lo)) by lia;
       rewrite Z2Nat.inj_succ by lia; reflexivity);
  simpl;
  replace (lo + Z.of_nat (Z.to_nat (ix - lo)))%Z with ix by
    (rewrite Z2Nat.id by lia; lia).

Ltac step_find_pow_at ix lo :=
  unfold find_pow_left_prefix_160 in *;
  replace (Z.to_nat ((ix + 1 - lo)%Z))
    with (S (Z.to_nat ((ix - lo)%Z))) by
      (replace (ix + 1 - lo)%Z with (Z.succ (ix - lo)) by lia;
       rewrite Z2Nat.inj_succ by lia; reflexivity);
  simpl;
  replace (lo + Z.of_nat (Z.to_nat (ix - lo)))%Z with ix by
    (rewrite Z2Nat.id by lia; lia).

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full op_pre (string_length payload + 1) (c_string payload)).
  - dump_pre_spatial.
    unfold operator_code_payload_160, operator_payload_valid_160 in *.
    match goal with
    | H : string_lib.valid_string payload /\
          string_lib.string_length payload < INT_MAX /\
          _ |- _ => destruct H as [? [? Hcases]]
    end.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]];
      subst; simpl in *; try (vm_compute in *; congruence); reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full op_pre (string_length payload + 1) (c_string payload)).
  - dump_pre_spatial.
    unfold operator_code_payload_160, operator_payload_valid_160 in *.
    match goal with
    | H : string_lib.valid_string payload /\
          string_lib.string_length payload < INT_MAX /\
          _ |- _ => destruct H as [? [? Hcases]]
    end.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]];
      subst; simpl in *; try (vm_compute in *; congruence); reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full op_pre (string_length payload + 1) (c_string payload)).
  - dump_pre_spatial.
    unfold operator_code_payload_160, operator_payload_valid_160 in *.
    match goal with
    | H : string_lib.valid_string payload /\
          string_lib.string_length payload < INT_MAX /\
          _ |- _ => destruct H as [? [? Hcases]]
    end.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]];
      subst; simpl in *; try (vm_compute in *; congruence); reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full op_pre (string_length payload + 1) (c_string payload)).
  - dump_pre_spatial.
    unfold operator_code_payload_160, operator_payload_valid_160 in *.
    match goal with
    | H : string_lib.valid_string payload /\
          string_lib.string_length payload < INT_MAX /\
          _ |- _ => destruct H as [? [? Hcases]]
    end.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]];
      subst; simpl in *; try (vm_compute in *; congruence); reflexivity.
Qed.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full op_pre (string_length payload + 1) (c_string payload)).
  - dump_pre_spatial.
    unfold operator_code_payload_160, operator_payload_valid_160 in *.
    match goal with
    | H : string_lib.valid_string payload /\
          string_lib.string_length payload < INT_MAX /\
          _ |- _ => destruct H as [? [? Hcases]]
    end.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]];
      subst; simpl in *; try (vm_compute in *; congruence); reflexivity.
Qed.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH6 as [_ Hrange].
    pose proof (Hrange (i + 1) ltac:(lia)) as Hr.
    assert (result * base_pre = Zpow_160 base_pre (i + 1)).
    { unfold Zpow_160. rewrite PreH7. replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia. rewrite Z.mul_comm. reflexivity. }
    unfold int_range_160 in Hr.
    lia.
  - dump_pre_spatial.
    destruct PreH6 as [_ Hrange].
    pose proof (Hrange (i + 1) ltac:(lia)) as Hr.
    assert (result * base_pre = Zpow_160 base_pre (i + 1)).
    { unfold Zpow_160. rewrite PreH7. replace (i + 1) with (Z.succ i) by lia.
      rewrite Z.pow_succ_r by lia. rewrite Z.mul_comm. reflexivity. }
    unfold int_range_160 in Hr.
    lia.
Qed.

Lemma proof_of_int_pow_entail_wit_1 : int_pow_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try solve [auto | lia].
    unfold Zpow_160 in *.
    rewrite PreH7.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite Z.mul_comm.
    reflexivity.
Qed.

Lemma proof_of_int_pow_return_wit_1 : int_pow_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    rewrite PreH7.
    replace i with exp_pre by lia.
    reflexivity.
Qed.

Lemma proof_of_eval_range_safety_wit_22 : eval_range_safety_wit_22.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_addsub_safe PreH12 PreH15 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160 in Hrange.
    rewrite <- PreH15 in Hrange.
    rewrite PreH1 in Hrange.
    simpl in Hrange.
    rewrite <- PreH2, <- PreH3 in Hrange.
    lia.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_addsub_safe PreH12 PreH15 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160 in Hrange.
    rewrite <- PreH15 in Hrange.
    rewrite PreH1 in Hrange.
    simpl in Hrange.
    rewrite <- PreH2, <- PreH3 in Hrange.
    lia.
Qed.

Lemma proof_of_eval_range_safety_wit_23 : eval_range_safety_wit_23.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_addsub_safe PreH12 PreH15 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160, is_addsub_code_160 in Hrange.
    rewrite <- PreH15 in Hrange.
    derive_addsub_hit PreH15 PreH4 idx lo_pre hi_pre ops_l Haddsub.
    destruct ((Znth idx ops_l 0 =? 0)%Z) eqn:Hz0.
    + apply Z.eqb_eq in Hz0; contradiction.
    + destruct ((Znth idx ops_l 0 =? 1)%Z) eqn:Hone.
      * try rewrite Hz0 in Hrange. try rewrite Hone in Hrange.
        apply Z.eqb_eq in Hone. simpl in Hrange.
        rewrite <- PreH2, <- PreH3 in Hrange. lia.
      * unfold is_addsub_code_160 in Haddsub.
        rewrite Hz0, Hone in Haddsub. discriminate.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_addsub_safe PreH12 PreH15 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160, is_addsub_code_160 in Hrange.
    rewrite <- PreH15 in Hrange.
    derive_addsub_hit PreH15 PreH4 idx lo_pre hi_pre ops_l Haddsub.
    destruct ((Znth idx ops_l 0 =? 0)%Z) eqn:Hz0.
    + apply Z.eqb_eq in Hz0; contradiction.
    + destruct ((Znth idx ops_l 0 =? 1)%Z) eqn:Hone.
      * try rewrite Hz0 in Hrange. try rewrite Hone in Hrange.
        apply Z.eqb_eq in Hone. simpl in Hrange.
        rewrite <- PreH2, <- PreH3 in Hrange. lia.
      * unfold is_addsub_code_160 in Haddsub.
        rewrite Hz0, Hone in Haddsub. discriminate.
Qed.

Lemma proof_of_eval_range_safety_wit_45 : eval_range_safety_wit_45.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_muldiv_safe PreH12 PreH13 PreH16 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160 in Hrange.
    rewrite <- PreH16 in Hrange.
    rewrite PreH1 in Hrange.
    simpl in Hrange.
    rewrite <- PreH2, <- PreH3 in Hrange.
    lia.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_muldiv_safe PreH12 PreH13 PreH16 Hrange lo_pre hi_pre ops_l.
    unfold int_range_160, apply_code_160 in Hrange.
    rewrite <- PreH16 in Hrange.
    rewrite PreH1 in Hrange.
    simpl in Hrange.
    rewrite <- PreH2, <- PreH3 in Hrange.
    lia.
Qed.

Lemma proof_of_eval_range_safety_wit_46 : eval_range_safety_wit_46.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_muldiv_safe PreH12 PreH13 PreH16 Hrange lo_pre hi_pre ops_l.
    rewrite <- PreH16 in Hdivmin.
    derive_muldiv_op3 PreH16 PreH4 PreH1 idx lo_pre hi_pre ops_l Hop3.
    specialize (Hdivmin Hop3).
    rewrite <- PreH2, <- PreH3 in Hdivmin.
    exact Hdivmin.
  - dump_pre_spatial.
    replace i with hi_pre in * by lia.
    expose_muldiv_safe PreH12 PreH13 PreH16 Hrange lo_pre hi_pre ops_l.
    rewrite <- PreH16 in Hdiv0.
    derive_muldiv_op3 PreH16 PreH4 PreH1 idx lo_pre hi_pre ops_l Hop3.
    specialize (Hdiv0 Hop3).
    rewrite <- PreH2 in Hdiv0.
    exact Hdiv0.
Qed.

Lemma proof_of_eval_range_entail_wit_1 : eval_range_entail_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  - unfold find_addsub_prefix_160.
    replace (lo_pre - lo_pre) with 0 by lia.
    reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_2_1 : eval_range_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_2_2 : eval_range_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_2_3 : eval_range_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_2_4 : eval_range_entail_wit_2_4.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_2_5 : eval_range_entail_wit_2_5.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  destruct ((Znth i ops_l 0 =? 0)%Z) eqn:Hz0.
  - apply Z.eqb_eq in Hz0; contradiction.
  - destruct ((Znth i ops_l 0 =? 1)%Z) eqn:Hz1.
    + apply Z.eqb_eq in Hz1; contradiction.
    + change (fun op : Z => ((op =? 0)%Z || (op =? 1)%Z)%bool)
        with is_addsub_code_160.
      simpl.
      exact PreH13.
Qed.

Lemma proof_of_eval_range_entail_wit_2_6 : eval_range_entail_wit_2_6.
Proof.
  pre_process.
  Right.
  entailer!.
  step_find_addsub_at i lo_pre.
  unfold is_addsub_code_160.
  destruct ((Znth i ops_l 0 =? 0)%Z) eqn:Hz0.
  - apply Z.eqb_eq in Hz0; contradiction.
  - destruct ((Znth i ops_l 0 =? 1)%Z) eqn:Hz1.
    + apply Z.eqb_eq in Hz1; contradiction.
    + change (fun op : Z => ((op =? 0)%Z || (op =? 1)%Z)%bool)
        with is_addsub_code_160.
      simpl.
      exact PreH13.
Qed.

Lemma proof_of_eval_range_entail_wit_3 : eval_range_entail_wit_3.
Proof.
  pre_process.
  Right.
  entailer!.
  - unfold find_muldiv_prefix_160.
    replace (lo_pre - lo_pre) with 0 by lia.
    reflexivity.
  - replace hi_pre with i by lia.
    rewrite <- PreH12. exact PreH13.
Qed.

Lemma proof_of_eval_range_entail_wit_4_1 : eval_range_entail_wit_4_1.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_4_2 : eval_range_entail_wit_4_2.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_4_3 : eval_range_entail_wit_4_3.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_4_4 : eval_range_entail_wit_4_4.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_4_5 : eval_range_entail_wit_4_5.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  destruct ((Znth i ops_l 0 =? 2)%Z) eqn:Hz2.
  - apply Z.eqb_eq in Hz2; contradiction.
  - destruct ((Znth i ops_l 0 =? 3)%Z) eqn:Hz3.
    + apply Z.eqb_eq in Hz3; contradiction.
    + change (fun op : Z => ((op =? 2)%Z || (op =? 3)%Z)%bool)
        with is_muldiv_code_160.
      simpl.
      exact PreH14.
Qed.

Lemma proof_of_eval_range_entail_wit_4_6 : eval_range_entail_wit_4_6.
Proof.
  pre_process.
  Right.
  entailer!.
  step_find_muldiv_at i lo_pre.
  unfold is_muldiv_code_160.
  destruct ((Znth i ops_l 0 =? 2)%Z) eqn:Hz2.
  - apply Z.eqb_eq in Hz2; contradiction.
  - destruct ((Znth i ops_l 0 =? 3)%Z) eqn:Hz3.
    + apply Z.eqb_eq in Hz3; contradiction.
    + change (fun op : Z => ((op =? 2)%Z || (op =? 3)%Z)%bool)
        with is_muldiv_code_160.
      simpl.
      exact PreH14.
Qed.

Lemma proof_of_eval_range_entail_wit_5 : eval_range_entail_wit_5.
Proof.
  pre_process.
  Right.
  entailer!.
  - unfold find_pow_left_prefix_160.
    replace (lo_pre - lo_pre) with 0 by lia.
    reflexivity.
  - replace hi_pre with i by lia.
    rewrite <- PreH13. exact PreH14.
Qed.

Lemma proof_of_eval_range_entail_wit_6_1 : eval_range_entail_wit_6_1.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_pow_at i lo_pre.
  rewrite <- PreH15.
  rewrite PreH16.
  unfold is_pow_code_160.
  rewrite PreH1.
  reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_6_2 : eval_range_entail_wit_6_2.
Proof.
  pre_process.
  Left.
  entailer!.
  step_find_pow_at i lo_pre.
  rewrite <- PreH14.
  destruct ((idx =? -1)%Z) eqn:Hidx.
  - apply Z.eqb_eq in Hidx; contradiction.
  - reflexivity.
Qed.

Lemma proof_of_eval_range_entail_wit_6_3 : eval_range_entail_wit_6_3.
Proof.
  pre_process.
  Right.
  entailer!.
  step_find_pow_at i lo_pre.
  rewrite <- PreH15.
  rewrite PreH16.
  destruct ((-1 =? -1)%Z) eqn:Hm; [|discriminate].
  unfold is_pow_code_160.
  destruct ((Znth i ops_l 0 =? 4)%Z) eqn:Hz4.
  - apply Z.eqb_eq in Hz4; contradiction.
  - reflexivity.
Qed.

Lemma proof_of_eval_range_return_wit_1 : eval_range_return_wit_1.
Proof.
  unfold eval_range_return_wit_1.
  left.
  intros.
  Intros.
  entailer!.
  unfold eval_range_160.
  destruct (Z.to_nat (hi_pre - lo_pre + 1)) as [| fuel] eqn:Hfuel.
  - unfold eval_range_safe_160 in PreH9.
    rewrite Hfuel in PreH9.
    contradiction.
  - simpl.
    destruct ((lo_pre =? hi_pre)%Z) eqn:Hlh.
    + apply Z.eqb_eq in Hlh.
      lia.
    + rewrite PreH10.
      simpl.
      rewrite PreH11.
      simpl.
      assert (Hpow : find_pow_left_prefix_160 ops_l lo_pre hi_pre = -1).
      { replace hi_pre with i by lia.
        rewrite <- PreH14. exact PreH15. }
      rewrite Hpow.
      reflexivity.
Qed.

Lemma proof_of_eval_range_return_wit_2 : eval_range_return_wit_2.
Proof.
  unfold eval_range_return_wit_2.
  left.
  intros.
  Intros.
  entailer!.
  unfold eval_range_160.
  destruct (Z.to_nat (hi_pre - lo_pre + 1)) as [| fuel] eqn:Hfuel.
  - unfold eval_range_safe_160 in PreH12.
    rewrite Hfuel in PreH12.
    contradiction.
  - simpl.
    destruct ((lo_pre =? hi_pre)%Z) eqn:Hlh.
    + apply Z.eqb_eq in Hlh; lia.
    + rewrite PreH13.
      simpl.
      rewrite PreH14.
      simpl.
      replace i with hi_pre in * by lia.
      rewrite <- PreH17.
      assert (Hop4 : Znth idx ops_l 0 = 4).
      { derive_pow_hit PreH17 PreH4 idx lo_pre hi_pre ops_l Hpowhit.
        unfold is_pow_code_160 in Hpowhit.
        apply Z.eqb_eq in Hpowhit.
        exact Hpowhit. }
      rewrite Hop4.
      simpl.
      rewrite PreH1.
      rewrite PreH2.
      rewrite PreH3.
      reflexivity.
Qed.

Lemma proof_of_eval_range_return_wit_3 : eval_range_return_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_return_wit_4 : eval_range_return_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_return_wit_5 : eval_range_return_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_return_wit_6 : eval_range_return_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_return_wit_7 : eval_range_return_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_6_pure : eval_range_partial_solve_wit_6_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_7_pure : eval_range_partial_solve_wit_7_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_13_pure : eval_range_partial_solve_wit_13_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_14_pure : eval_range_partial_solve_wit_14_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_17_pure : eval_range_partial_solve_wit_17_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_18_pure : eval_range_partial_solve_wit_18_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_eval_range_partial_solve_wit_19_pure : eval_range_partial_solve_wit_19_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_1 : do_algebra_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_2_1 : do_algebra_entail_wit_2_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_2_2 : do_algebra_entail_wit_2_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_3 : do_algebra_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_4_1 : do_algebra_entail_wit_4_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_4_2 : do_algebra_entail_wit_4_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_entail_wit_5 : do_algebra_entail_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_6_pure : do_algebra_partial_solve_wit_6_pure.
Proof.
  pre_process.
Qed.

Lemma proof_of_do_algebra_partial_solve_wit_7_pure : do_algebra_partial_solve_wit_7_pure.
Proof.
  pre_process.
Qed.
