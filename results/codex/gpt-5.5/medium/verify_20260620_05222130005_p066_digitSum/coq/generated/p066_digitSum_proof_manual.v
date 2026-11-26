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
From SimpleC.EE.CAV.verify_20260620_05222130005_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l,
      Hlen : Zlength l = len |- _ =>
        rewrite Hsum;
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0);
        [ pose proof (Hrange i ltac:(lia) ltac:(lia)) as [_ Hbound]; lia
        | symmetry; apply app_Znth1; lia ]
    end.
  - match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l,
      Hlen : Zlength l = len |- _ =>
        rewrite Hsum;
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0);
        [ pose proof (Hrange i ltac:(lia) ltac:(lia)) as [_ Hbound]; lia
        | symmetry; apply app_Znth1; lia ]
    end.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold sum_upper_upto. simpl. reflexivity.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H10.
    assert (Hnth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0)
      by (apply app_Znth1; lia).
    assert (Hupper : is_upper (Znth i l 0) = true).
    { unfold is_upper. apply andb_true_intro; split; apply Z.leb_le;
      rewrite <- Hnth_app; lia. }
    assert (Hfirstn_succ :
      forall (xs : list Z) (n : nat) (d : Z),
        (n < length xs)%nat ->
        firstn (S n) xs = firstn n xs ++ nth n xs d :: nil).
    { induction xs as [|x xs IH]; intros n d Hn; destruct n; simpl in *; try lia.
      - reflexivity.
      - rewrite (IH n d) by lia. reflexivity. }
    assert (Hsum_single :
      forall (xs : list Z) (x : Z),
        sum_upper_list (xs ++ x :: nil) =
        sum_upper_list xs + (if is_upper x then x else 0)).
    { induction xs as [|y ys IH]; intros x; simpl.
      - lia.
      - rewrite IH. destruct (is_upper y); destruct (is_upper x); lia. }
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl (Z.to_nat 1).
    rewrite Nat.add_1_r.
    rewrite Hfirstn_succ with (d := 0).
    + rewrite Hsum_single.
      unfold Znth in *.
      rewrite Hupper.
      lia.
    + rewrite Zlength_correct in H4.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H9.
    assert (Hnth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0)
      by (apply app_Znth1; lia).
    assert (Hupper : is_upper (Znth i l 0) = false).
    { unfold is_upper. destruct (Z.leb 65 (Znth i l 0)) eqn:E.
      - apply Z.leb_le in E. rewrite <- Hnth_app in E. lia.
      - reflexivity. }
    assert (Hfirstn_succ :
      forall (xs : list Z) (n : nat) (d : Z),
        (n < length xs)%nat ->
        firstn (S n) xs = firstn n xs ++ nth n xs d :: nil).
    { induction xs as [|x xs IH]; intros n d Hn; destruct n; simpl in *; try lia.
      - reflexivity.
      - rewrite (IH n d) by lia. reflexivity. }
    assert (Hsum_single :
      forall (xs : list Z) (x : Z),
        sum_upper_list (xs ++ x :: nil) =
        sum_upper_list xs + (if is_upper x then x else 0)).
    { induction xs as [|y ys IH]; intros x; simpl.
      - lia.
      - rewrite IH. destruct (is_upper y); destruct (is_upper x); lia. }
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl (Z.to_nat 1).
    rewrite Nat.add_1_r.
    rewrite Hfirstn_succ with (d := 0).
    + rewrite Hsum_single.
      unfold Znth in *.
      rewrite Hupper.
      lia.
    + rewrite Zlength_correct in H3.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite H10.
    assert (Hnth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0)
      by (apply app_Znth1; lia).
    assert (Hupper : is_upper (Znth i l 0) = false).
    { unfold is_upper. destruct (Z.leb (Znth i l 0) 90) eqn:E.
      - apply Z.leb_le in E. rewrite <- Hnth_app in E. lia.
      - destruct (Z.leb 65 (Znth i l 0)); reflexivity. }
    assert (Hfirstn_succ :
      forall (xs : list Z) (n : nat) (d : Z),
        (n < length xs)%nat ->
        firstn (S n) xs = firstn n xs ++ nth n xs d :: nil).
    { induction xs as [|x xs IH]; intros n d Hn; destruct n; simpl in *; try lia.
      - reflexivity.
      - rewrite (IH n d) by lia. reflexivity. }
    assert (Hsum_single :
      forall (xs : list Z) (x : Z),
        sum_upper_list (xs ++ x :: nil) =
        sum_upper_list xs + (if is_upper x then x else 0)).
    { induction xs as [|y ys IH]; intros x; simpl.
      - lia.
      - rewrite IH. destruct (is_upper y); destruct (is_upper x); lia. }
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl (Z.to_nat 1).
    rewrite Nat.add_1_r.
    rewrite Hfirstn_succ with (d := 0).
    + rewrite Hsum_single.
      unfold Znth in *.
      rewrite Hupper.
      lia.
    + rewrite Zlength_correct in H4.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
Qed. 

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial.
    + assumption.
    + unfold problem_66_spec.
      match goal with
      | Hge : i >= len,
        Hle : i <= len,
        Hsum : sum = sum_upper_upto i l,
        Hlen : Zlength l = len |- _ =>
          assert (Hi : i = len) by lia;
          rewrite Hsum, Hi;
          unfold sum_upper_upto;
          rewrite <- Hlen;
          rewrite Zlength_correct;
          rewrite Nat2Z.id;
          rewrite firstn_all;
          reflexivity
      end.
Qed. 
