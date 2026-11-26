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
From SimpleC.EE.CAV.verify_20260622_02420426260_p109_move_one_ball Require Import p109_move_one_ball_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p109_move_one_ball.
Local Open Scope sac.

Lemma count_descents_prefix_1 : forall l, count_descents_prefix 1 l = 0.
Proof.
  intros l.
  unfold count_descents_prefix.
  simpl.
  reflexivity.
Qed.

Lemma count_descents_prefix_nat_S : forall (n : nat) (l : list Z),
  count_descents_prefix_nat (S (S n)) l =
  count_descents_prefix_nat (S n) l +
  (if Z.ltb (Znth (Z.of_nat (S n)) l 0) (Znth (Z.of_nat n) l 0) then 1 else 0).
Proof.
  intros n l.
  unfold count_descents_prefix_nat at 1.
  f_equal.
  replace (Z.of_nat (S n) - 1) with (Z.of_nat n).
  - reflexivity.
  - rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma count_descents_prefix_S : forall (i : Z) (l : list Z),
  1 <= i -> i < Zlength l ->
  count_descents_prefix (i + 1) l = count_descents_prefix i l +
    (if Z.ltb (Znth i l 0) (Znth (i - 1) l 0) then 1 else 0).
Proof.
  intros i l Hi1 Hil.
  unfold count_descents_prefix.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  destruct (Z.to_nat i) eqn:Hi_nat.
  - exfalso. lia.
  - rewrite count_descents_prefix_nat_S.
    assert (Hi_eq : i = Z.of_nat (S n)).
    { rewrite <- Hi_nat. rewrite Z2Nat.id; lia. }
    assert (Hi_pred : i - 1 = Z.of_nat n).
    { rewrite Hi_eq. rewrite Nat2Z.inj_succ. lia. }
    rewrite Hi_pred, Hi_eq.
    reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_5 : p109_move_one_ball_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | H: descents_int_range input_l |- _ =>
        unfold descents_int_range in H; destruct H as [Hprefix _]
    end.
    assert (Hi_bounds : 1 <= i < Zlength input_l) by lia.
    specialize (Hprefix i Hi_bounds).
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | H: descents_int_range input_l |- _ =>
        unfold descents_int_range in H; destruct H as [_ [Hcyclic _]]
    end.
    match goal with
    | H: num = count_descents_prefix i input_l |- _ => rewrite H
    end.
    assert (Hi : i = Zlength input_l) by lia.
    rewrite Hi.
    unfold cyclic_descents in Hcyclic.
    assert (Hadd : (if Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) then 1 else 0) = 1).
    { assert (Hlt_znth : Znth 0 input_l 0 < Znth (Zlength input_l - 1) input_l 0).
      { match goal with
        | H: Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ =>
            match goal with
            | Hlen: arr_size_pre = Zlength input_l |- _ => rewrite Hlen in H; lia
            end
        end. }
      assert (Hlt : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      { apply Z.ltb_lt. exact Hlt_znth. }
      rewrite Hlt. reflexivity. }
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: num = count_descents_prefix i input_l |- _ => rewrite H
      end.
      rewrite count_descents_prefix_S by lia.
      match goal with
      | H: Znth i input_l 0 < Znth (i - 1) input_l 0 |- _ =>
          assert (Hlt : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = true) by (apply Z.ltb_lt; lia)
      end.
      rewrite Hlt.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | H: num = count_descents_prefix i input_l |- _ => rewrite H
      end.
      rewrite count_descents_prefix_S by lia.
      match goal with
      | H: Znth i input_l 0 >= Znth (i - 1) input_l 0 |- _ =>
          assert (Hlt : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = false) by (apply Z.ltb_nlt; lia)
      end.
      rewrite Hlt.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    right.
    split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      match goal with
      | H: num = count_descents_prefix _ input_l |- _ =>
          rewrite Hi in H;
          unfold cyclic_descents;
          rewrite <- H
      end.
      assert (Hlast : Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0).
      { match goal with
        | H: arr_size_pre = Zlength input_l |- _ =>
            replace (Zlength input_l - 1) with (arr_size_pre - 1) by lia
        end.
        match goal with
        | H: Znth (arr_size_pre - 1) input_l 0 <= Znth 0 input_l 0 |- _ => exact H
        end. }
      assert (Hif : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
      { apply Z.ltb_nlt. lia. }
      rewrite Hif.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    right.
    split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      match goal with
      | H: num = count_descents_prefix _ input_l |- _ =>
          rewrite Hi in H;
          unfold cyclic_descents;
          rewrite <- H
      end.
      assert (Hlast : Znth (Zlength input_l - 1) input_l 0 > Znth 0 input_l 0).
      { match goal with
        | H: arr_size_pre = Zlength input_l |- _ =>
            replace (Zlength input_l - 1) with (arr_size_pre - 1) by lia
        end.
        match goal with
        | H: Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => exact H
        end. }
      assert (Hif : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      { apply Z.ltb_lt. lia. }
      rewrite Hif.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    left.
    split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      match goal with
      | H: num = count_descents_prefix _ input_l |- _ =>
          rewrite Hi in H;
          unfold cyclic_descents;
          rewrite <- H
      end.
      assert (Hlast : Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0).
      { match goal with
        | H: arr_size_pre = Zlength input_l |- _ =>
            replace (Zlength input_l - 1) with (arr_size_pre - 1) by lia
        end.
        match goal with
        | H: Znth (arr_size_pre - 1) input_l 0 <= Znth 0 input_l 0 |- _ => exact H
        end. }
      assert (Hif : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
      { apply Z.ltb_nlt. lia. }
      rewrite Hif.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec.
    left.
    split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      match goal with
      | H: num = count_descents_prefix _ input_l |- _ =>
          rewrite Hi in H;
          unfold cyclic_descents;
          rewrite <- H
      end.
      assert (Hlast : Znth (Zlength input_l - 1) input_l 0 > Znth 0 input_l 0).
      { match goal with
        | H: arr_size_pre = Zlength input_l |- _ =>
            replace (Zlength input_l - 1) with (arr_size_pre - 1) by lia
        end.
        match goal with
        | H: Znth (arr_size_pre - 1) input_l 0 > Znth 0 input_l 0 |- _ => exact H
        end. }
      assert (Hif : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      { apply Z.ltb_lt. lia. }
      rewrite Hif.
      lia.
Qed.
