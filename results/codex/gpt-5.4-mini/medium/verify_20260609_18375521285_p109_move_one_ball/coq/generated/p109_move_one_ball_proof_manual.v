Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.SL Require Import CommonAssertion.
From SimpleC.EE.CAV.verify_20260609_18375521285_p109_move_one_ball Require Import p109_move_one_ball_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p109_move_one_ball.
Local Open Scope sac.

Lemma proof_of_p109_move_one_ball_safety_wit_5 : p109_move_one_ball_safety_wit_5.
Proof.
  pre_process.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [Hcount [_ _]]
  end.
  assert (Hbound : 1 <= i < Zlength input_l) by lia.
  pose proof (Hcount i Hbound) as Hrange.
  subst num.
  destruct Hrange as [Hlow Hhigh].
  eapply coq_prop_andp_right.
  - entailer!.
  - exact Hhigh.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [_ [Hcyc _]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Heq : arr_size_pre = Zlength input_l) by lia.
  unfold cyclic_descents in Hcyc.
  rewrite <- Heq in Hcyc.
  assert (Hwrap_lt : Znth 0 input_l 0 < Znth (arr_size_pre - 1) input_l 0) by lia.
  assert (Hwrap : Z.ltb (Znth 0 input_l 0) (Znth (arr_size_pre - 1) input_l 0) = true)
    by (apply Z.ltb_lt; exact Hwrap_lt).
  rewrite Hwrap in Hcyc.
  subst num.
  destruct Hcyc as [Hlow Hhigh].
  eapply coq_prop_andp_right.
  - entailer!.
  - exact Hhigh.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split; try lia.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi : i + 1 = arr_size_pre) by lia.
  assert (Hsplit :
            IntArray.full arr_pre arr_size_pre input_l
            |-- (((arr_pre + (i * sizeof(INT))) # Int |-> (Znth i input_l 0))
                 ** IntArray.missing_i arr_pre i 0 arr_size_pre input_l)).
  {
    sep_apply (IntArray.full_split_to_missing_i arr_pre i arr_size_pre input_l (Znth i input_l 0)); lia.
  }
  sep_apply Hsplit.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [Hcount [_ Himpl]]
  end.
  assert (Hsucc :
            count_descents_prefix (i + 1) input_l =
            count_descents_prefix i input_l +
            (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0)).
  {
    unfold count_descents_prefix.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hcmp : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = true)
    by (apply Z.ltb_lt; exact H).
  rewrite Hcmp in Hsucc.
  rewrite Hsucc.
  subst num.
  repeat split; try lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi : i + 1 = arr_size_pre) by lia.
  assert (Hsplit :
            IntArray.full arr_pre arr_size_pre input_l
            |-- (((arr_pre + (i * sizeof(INT))) # Int |-> (Znth i input_l 0))
                 ** IntArray.missing_i arr_pre i 0 arr_size_pre input_l)).
  {
    sep_apply (IntArray.full_split_to_missing_i arr_pre i arr_size_pre input_l (Znth i input_l 0)); lia.
  }
  sep_apply Hsplit.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [Hcount [_ Himpl]]
  end.
  assert (Hsucc :
            count_descents_prefix (i + 1) input_l =
            count_descents_prefix i input_l +
            (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0)).
  {
    unfold count_descents_prefix.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    repeat rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hcmp : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = false)
    by (apply Z.ltb_ge; exact H0).
  rewrite Hcmp in Hsucc.
  rewrite Hsucc.
  subst num.
  repeat split; try lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [_ [Hcyc Himpl]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  unfold problem_109_spec, cyclic_descents.
  right.
  split; [lia|].
  assert (Hcmp : Z.ltb (Znth (arr_size_pre - 1) input_l 0) (Znth 0 input_l 0) = false)
    by (apply Z.ltb_ge; exact H0).
  rewrite Hcmp.
  subst num.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [_ [Hcyc Himpl]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  unfold problem_109_spec, cyclic_descents.
  right.
  split; [lia|].
  assert (Hcmp : Z.ltb (Znth (arr_size_pre - 1) input_l 0) (Znth 0 input_l 0) = true)
    by (apply Z.ltb_lt; exact H0).
  rewrite Hcmp.
  subst num.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [_ [Hcyc Himpl]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  unfold problem_109_spec, cyclic_descents.
  left.
  split; [lia|].
  assert (Hcmp : Z.ltb (Znth (arr_size_pre - 1) input_l 0) (Znth 0 input_l 0) = false)
    by (apply Z.ltb_ge; exact H0).
  rewrite Hcmp.
  subst num.
  lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  repeat match goal with
  | H : descents_int_range _ |- _ => destruct H as [_ [Hcyc Himpl]]
  end.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  unfold problem_109_spec, cyclic_descents.
  left.
  split; [lia|].
  assert (Hcmp : Z.ltb (Znth (arr_size_pre - 1) input_l 0) (Znth 0 input_l 0) = true)
    by (apply Z.ltb_lt; exact H0).
  rewrite Hcmp.
  subst num.
  lia.
Qed.
