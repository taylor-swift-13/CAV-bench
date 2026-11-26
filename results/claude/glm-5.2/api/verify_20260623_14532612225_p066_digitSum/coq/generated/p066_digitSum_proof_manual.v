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
From SimpleC.EE.CAV.verify_20260623_14532612225_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma firstn_S_split : forall (n : nat) (l : list Z),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ nth n l 0 :: nil.
Proof.
  induction n; intros l Hlt.
  - destruct l; simpl in *; [lia | reflexivity].
  - destruct l as [|x l']; simpl in *; [lia | f_equal; apply IHn; lia].
Qed.

Lemma sum_upper_list_app : forall (l1 l2 : list Z),
  sum_upper_list (l1 ++ l2) = sum_upper_list l1 + sum_upper_list l2.
Proof.
  induction l1; intros l2; simpl.
  - reflexivity.
  - rewrite IHl1. lia.
Qed.

Lemma sum_upper_upto_succ : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  sum_upper_upto (i + 1) l =
    sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0).
Proof.
  intros i l Hi Hlen.
  unfold sum_upper_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite firstn_S_split.
  - rewrite sum_upper_list_app. simpl. unfold Znth.
    destruct (is_upper (nth (Z.to_nat i) l 0)); lia.
  - rewrite Zlength_correct in Hlen. lia.
Qed.

Lemma firstn_all_Zlength : forall (l : list Z),
  firstn (Z.to_nat (Zlength l)) l = l.
Proof.
  intros l.
  rewrite Zlength_correct, Nat2Z.id.
  apply firstn_all.
Qed.

Lemma is_upper_true_iff : forall x,
  is_upper x = true <-> 65 <= x <= 90.
Proof.
  intros x. unfold is_upper. rewrite andb_true_iff.
  do 2 rewrite Z.leb_le. tauto.
Qed.

Lemma is_upper_false_lt : forall x,
  x < 65 -> is_upper x = false.
Proof.
  intros x H. unfold is_upper.
  rewrite andb_false_iff. left.
  apply Z.leb_nle. lia.
Qed.

Lemma is_upper_false_gt : forall x,
  x > 90 -> is_upper x = false.
Proof.
  intros x H. unfold is_upper.
  rewrite andb_false_iff. right.
  apply Z.leb_nle. lia.
Qed.

Lemma Znth_app_lt : forall (i : Z) (l : list Z) (l2 : list Z),
  0 <= i < Zlength l ->
  Znth i (l ++ l2) 0 = Znth i l 0.
Proof.
  intros. apply app_Znth1. exact H.
Qed.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  rewrite Znth_app_lt by lia.
  match goal with
  | Hr : digit_sum_int_range l, Hi : 0 <= i, Hlt : i < len, Hzl : Zlength l = len |- _ =>
    unfold digit_sum_int_range in Hr;
    destruct (Hr i Hi) as [_ Hbound]; [rewrite Hzl; exact Hlt |]
  end.
  split_pures.
  - dump_pre_spatial. match goal with H : sum = sum_upper_upto i l |- _ => rewrite H; lia end.
  - dump_pre_spatial. match goal with H : sum = sum_upper_upto i l |- _ => rewrite H; lia end.
Qed.

Ltac finish_entail_pures :=
  split_pures;
  repeat (first
    [ dump_pre_spatial; lia
    | dump_pre_spatial; assumption
    | match goal with
      | |- ?x = ?x => reflexivity
      | H : ?x = sum_upper_upto _ _ |- ?x = sum_upper_upto _ _ => exact H
      | |- sum_upper_upto _ _ = _ => reflexivity
      end ]).

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  rewrite H.
  split_pure_spatial.
  - cancel.
  - split_pures;
    first
      [ dump_pre_spatial; unfold sum_upper_upto; simpl; reflexivity
      | dump_pre_spatial; lia
      | dump_pre_spatial; assumption ];
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial; assumption).
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  assert (H_eq_n: Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply Znth_app_lt. lia. }
  assert (H_upper: is_upper (Znth i l 0) = true).
  { apply is_upper_true_iff. rewrite <- H_eq_n. lia. }
  assert (H_sum_eq: sum = sum_upper_upto i l).
  { match goal with H : sum = sum_upper_upto i l |- _ => exact H end. }
  assert (H_succ: sum_upper_upto (i + 1) l = sum_upper_upto i l + Znth i l 0).
  { rewrite sum_upper_upto_succ by lia. rewrite H_upper. reflexivity. }
  rewrite H_eq_n. rewrite H_succ. rewrite H_sum_eq.
  split_pure_spatial.
  - cancel.
  - split_pures;
    first
      [ dump_pre_spatial; reflexivity
      | dump_pre_spatial; lia
      | dump_pre_spatial; assumption ].
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  assert (H_eq_n: Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply Znth_app_lt. lia. }
  assert (H_low: is_upper (Znth i l 0) = false).
  { apply is_upper_false_lt. rewrite <- H_eq_n. lia. }
  assert (H_sum_eq: sum = sum_upper_upto i l).
  { match goal with H : sum = sum_upper_upto i l |- _ => exact H end. }
  assert (H_succ: sum_upper_upto (i + 1) l = sum_upper_upto i l).
  { rewrite sum_upper_upto_succ by lia. rewrite H_low. lia. }
  rewrite <- H_succ in H_sum_eq.
  split_pure_spatial.
  - cancel.
  - split_pures;
    first
      [ dump_pre_spatial; exact H_sum_eq
      | dump_pre_spatial; lia
      | dump_pre_spatial; assumption ].
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  assert (H_eq_n: Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { apply Znth_app_lt. lia. }
  assert (H_high: is_upper (Znth i l 0) = false).
  { apply is_upper_false_gt. rewrite <- H_eq_n. lia. }
  assert (H_sum_eq: sum = sum_upper_upto i l).
  { match goal with H : sum = sum_upper_upto i l |- _ => exact H end. }
  assert (H_succ: sum_upper_upto (i + 1) l = sum_upper_upto i l).
  { rewrite sum_upper_upto_succ by lia. rewrite H_high. lia. }
  rewrite <- H_succ in H_sum_eq.
  split_pure_spatial.
  - cancel.
  - split_pures;
    first
      [ dump_pre_spatial; exact H_sum_eq
      | dump_pre_spatial; lia
      | dump_pre_spatial; assumption ].
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  assert (Hi: i = len) by lia.
  rewrite Hi in *.
  assert (H_sum_eq: sum = sum_upper_upto len l).
  { match goal with H : sum = sum_upper_upto len l |- _ => exact H end. }
  assert (H_Zl: Zlength l = len).
  { match goal with H : Zlength l = len |- _ => exact H end. }
  assert (H_full: sum_upper_upto len l = sum_upper_list l).
  { unfold sum_upper_upto. rewrite <- H_Zl. rewrite firstn_all_Zlength. reflexivity. }
  rewrite H_full in H_sum_eq.
  split_pure_spatial.
  - cancel.
  - split_pures;
    first
      [ dump_pre_spatial; unfold problem_66_spec; exact H_sum_eq
      | dump_pre_spatial; assumption ].
Qed.
