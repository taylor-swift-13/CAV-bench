Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_0104064411_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial; [
    cancel (((&("n")) # Int |-> len));
    cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil))
  |].
  split_pures; dump_pre_spatial; auto; try lia;
    try (unfold angle_level_upto; simpl; reflexivity);
    try (unfold angle_nonnegative_prefix; intros k Hk; lia).
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2 : p056_correct_bracketing_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia.
  match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
  unfold angle_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
    (rewrite app_Znth1 by lia; reflexivity).
  match goal with Hgt : Znth i (l ++ 0 :: nil) 0 = 62 |- _ => rewrite Happ in Hgt; rewrite Hgt end.
  unfold angle_delta.
  cbn; lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_1 : p056_correct_bracketing_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia.
  - match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
      (rewrite app_Znth1 by lia; reflexivity).
    match goal with
    | Hne62 : Znth i (l ++ 0 :: nil) 0 <> 62,
      Hne60 : Znth i (l ++ 0 :: nil) 0 <> 60 |- _ =>
        rewrite Happ in Hne62, Hne60
    end.
    match goal with Hpre : problem_56_pre l |- _ =>
      unfold problem_56_pre in Hpre; rewrite Forall_forall in Hpre
    end.
    assert (Hin : In (Znth i l 0) l) by
      (unfold Znth; apply nth_In;
       match goal with
       | Hlen : Zlength l = len |- _ => rewrite Zlength_correct in Hlen; lia
       end).
    match goal with Hpre : forall x : Z, In x l -> x = 60 \/ x = 62 |- _ =>
      pose proof (Hpre _ Hin) as Hi
    end.
    unfold angle_delta.
    destruct Hi as [Hi | Hi]; rewrite Hi in *; cbn; lia.
  - unfold angle_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i).
    + subst k.
      assert (Hstep : level = angle_level_upto (i + 1) l).
      {
        match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
        unfold angle_level_upto.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
          (rewrite app_Znth1 by lia; reflexivity).
        match goal with
        | Hne62 : Znth i (l ++ 0 :: nil) 0 <> 62,
          Hne60 : Znth i (l ++ 0 :: nil) 0 <> 60 |- _ =>
            rewrite Happ in Hne62, Hne60
        end.
        match goal with Hpre : problem_56_pre l |- _ =>
          unfold problem_56_pre in Hpre; rewrite Forall_forall in Hpre
        end.
        assert (Hin : In (Znth i l 0) l) by
          (unfold Znth; apply nth_In;
           match goal with
           | Hlen : Zlength l = len |- _ => rewrite Zlength_correct in Hlen; lia
           end).
        match goal with Hpre : forall x : Z, In x l -> x = 60 \/ x = 62 |- _ =>
          pose proof (Hpre _ Hin) as Hi
        end.
        unfold angle_delta.
        destruct Hi as [Hi | Hi]; rewrite Hi in *; cbn; lia.
      }
      rewrite <- Hstep. lia.
    + match goal with
      | Hpref : forall k : Z, 0 <= k < i -> 0 <= angle_level_upto (k + 1) l |- _ =>
          apply Hpref; lia
      end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_2 : p056_correct_bracketing_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia.
  - match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
      (rewrite app_Znth1 by lia; reflexivity).
    match goal with Hgt : Znth i (l ++ 0 :: nil) 0 = 62 |- _ => rewrite Happ in Hgt; rewrite Hgt end.
    unfold angle_delta.
    cbn; lia.
  - unfold angle_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i).
    + subst k.
      assert (Hstep : level - 1 = angle_level_upto (i + 1) l).
      {
        match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
        unfold angle_level_upto.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
          (rewrite app_Znth1 by lia; reflexivity).
        match goal with Hgt : Znth i (l ++ 0 :: nil) 0 = 62 |- _ => rewrite Happ in Hgt; rewrite Hgt end.
        unfold angle_delta.
        cbn; lia.
      }
      rewrite <- Hstep. lia.
    + match goal with
      | Hpref : forall k : Z, 0 <= k < i -> 0 <= angle_level_upto (k + 1) l |- _ =>
          apply Hpref; lia
      end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_3_3 : p056_correct_bracketing_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia.
  - match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
    unfold angle_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
      (rewrite app_Znth1 by lia; reflexivity).
    match goal with Hlt : Znth i (l ++ 0 :: nil) 0 = 60 |- _ => rewrite Happ in Hlt; rewrite Hlt end.
    unfold angle_delta.
    cbn; lia.
  - unfold angle_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z.eq_dec k i).
    + subst k.
      assert (Hstep : level + 1 = angle_level_upto (i + 1) l).
      {
        match goal with Hlev : level = angle_level_upto i l |- _ => rewrite Hlev end.
        unfold angle_level_upto.
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        assert (Happ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by
          (rewrite app_Znth1 by lia; reflexivity).
        match goal with Hlt : Znth i (l ++ 0 :: nil) 0 = 60 |- _ => rewrite Happ in Hlt; rewrite Hlt end.
        unfold angle_delta.
        cbn; lia.
      }
      rewrite <- Hstep. lia.
    + match goal with
      | Hpref : forall k : Z, 0 <= k < i -> 0 <= angle_level_upto (k + 1) l |- _ =>
          apply Hpref; lia
      end.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_4 : p056_correct_bracketing_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia;
    try (assert (Hi : i = len) by lia; subst i; auto).
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_5 : p056_correct_bracketing_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto; try lia;
    try (assert (Hi : i = len) by lia; subst i; auto).
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto.
  unfold problem_56_spec, bool_of, angle_balanced.
  change (1 =? 1)%Z with true.
  split; intro Htriv.
  - split.
    + match goal with
      | Hlen : Zlength l = len,
        Hlev : level = angle_level_upto len l |- _ =>
          rewrite Hlen; rewrite <- Hlev; lia
      end.
    + match goal with
      | Hlen : Zlength l = len,
        Hpref : angle_nonnegative_prefix len l |- _ =>
          rewrite Hlen; exact Hpref
      end.
  - reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto.
  unfold problem_56_spec, bool_of, angle_balanced.
  change (0 =? 1)%Z with false.
  split; intro Hbal.
  - discriminate.
  - destruct Hbal as [Hbal _].
    match goal with
    | Hlen : Zlength l = len,
      Hlev : level = angle_level_upto len l,
      Hnz : level <> 0 |- _ =>
        rewrite Hlen in Hbal; rewrite <- Hlev in Hbal; contradiction
    end.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial; [cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)) |].
  split_pures; dump_pre_spatial; auto.
  unfold problem_56_spec, bool_of, angle_balanced.
  change (0 =? 1)%Z with false.
  split; intro Hbal.
  - discriminate.
  - destruct Hbal as [_ Hpref].
    specialize (Hpref i ltac:(lia)).
    match goal with
    | Hlev : level = angle_level_upto (i + 1) l,
      Hneg : level < 0 |- _ =>
        rewrite <- Hlev in Hpref; lia
    end.
Qed.
