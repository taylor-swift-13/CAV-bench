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
From SimpleC.EE.CAV.verify_20260625_1021123775_p109_move_one_ball Require Import p109_move_one_ball_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p109_move_one_ball.
Local Open Scope sac.

(* Helper lemma: one step of count_descents_prefix *)
Lemma count_descents_prefix_step :
  forall i arr,
    1 <= i ->
    count_descents_prefix (i + 1) arr =
    count_descents_prefix i arr +
    (if Z.ltb (Znth i arr 0) (Znth (i - 1) arr 0) then 1 else 0).
Proof.
  intros i arr Hi.
  unfold count_descents_prefix.
  assert (Hge0 : 0 <= i) by lia.
  assert (Hadd : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. simpl. rewrite Nat.add_1_r. reflexivity. }
  rewrite Hadd.
  destruct (Z.to_nat i) as [|m] eqn:E.
  - exfalso.
    pose proof (Z2Nat.id i Hge0) as Hid.
    rewrite E in Hid. cbn in Hid. lia.
  - assert (Hid : Z.of_nat (S m) = i) by (rewrite <- E; apply Z2Nat.id; lia).
    change (count_descents_prefix_nat (S (S m)) arr) with
      (count_descents_prefix_nat (S m) arr +
       (if Z.ltb (Znth (Z.of_nat (S m)) arr 0) (Znth (Z.of_nat (S m) - 1) arr 0)
        then 1 else 0)).
    rewrite Hid. reflexivity.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_5 : p109_move_one_ball_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct H7 as [Hrange [Hcyc Hbridge]].
    assert (Hpre : 1 <= i < Zlength input_l) by (split; [exact H1 | rewrite <- H5; exact H0]).
    specialize (Hrange i Hpre).
    rewrite <- H8 in Hrange. lia.
  - dump_pre_spatial.
    destruct H7 as [Hrange [Hcyc Hbridge]].
    assert (Hpre : 1 <= i < Zlength input_l) by (split; [exact H1 | rewrite <- H5; exact H0]).
    specialize (Hrange i Hpre).
    rewrite <- H8 in Hrange. lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct H7 as [Hrange [Hcyc Hbridge]].
    assert (Hi : i = Zlength input_l) by (rewrite <- H5; lia).
    rewrite Hi in H8.
    unfold cyclic_descents in Hcyc.
    assert (Hwrap : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { apply Z.ltb_lt. rewrite <- H5. lia. }
    rewrite Hwrap in Hcyc. cbn iota in Hcyc.
    rewrite <- H8 in Hcyc. lia.
  - dump_pre_spatial.
    destruct H7 as [Hrange [Hcyc Hbridge]].
    assert (Hi : i = Zlength input_l) by (rewrite <- H5; lia).
    rewrite Hi in H8.
    unfold cyclic_descents in Hcyc.
    assert (Hwrap : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { apply Z.ltb_lt. rewrite <- H5. lia. }
    rewrite Hwrap in Hcyc. cbn iota in Hcyc.
    rewrite <- H8 in Hcyc. lia.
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
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite count_descents_prefix_step by lia.
      rewrite H8.
      assert (Hif : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = true).
      { apply Z.ltb_lt. exact H. }
      rewrite Hif. cbn iota. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite count_descents_prefix_step by lia.
      rewrite H8.
      assert (Hif : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = false).
      { apply Z.ltb_ge. lia. }
      rewrite Hif. cbn iota. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. right. split. reflexivity.
    unfold cyclic_descents.
    assert (Hi : i = Zlength input_l) by (rewrite <- H6; lia).
    rewrite Hi in H9.
    assert (Hle : Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0).
    { rewrite <- H6. exact H0. }
    destruct (Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0)) eqn:Heq.
    + exfalso. apply Z.ltb_lt in Heq. lia.
    + cbn iota. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. right. split. reflexivity.
    unfold cyclic_descents.
    assert (Hi : i = Zlength input_l) by (rewrite <- H6; lia).
    rewrite Hi in H9.
    assert (Hgt : Znth 0 input_l 0 < Znth (Zlength input_l - 1) input_l 0).
    { rewrite <- H6. lia. }
    destruct (Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0)) eqn:Heq.
    + cbn iota. lia.
    + exfalso. apply Z.ltb_ge in Heq. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. left. split. reflexivity.
    unfold cyclic_descents.
    assert (Hi : i = Zlength input_l) by (rewrite <- H6; lia).
    rewrite Hi in H9.
    assert (Hle : Znth (Zlength input_l - 1) input_l 0 <= Znth 0 input_l 0).
    { rewrite <- H6. exact H0. }
    destruct (Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0)) eqn:Heq.
    + exfalso. apply Z.ltb_lt in Heq. lia.
    + cbn iota. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. left. split. reflexivity.
    unfold cyclic_descents.
    assert (Hi : i = Zlength input_l) by (rewrite <- H6; lia).
    rewrite Hi in H9.
    assert (Hgt : Znth 0 input_l 0 < Znth (Zlength input_l - 1) input_l 0).
    { rewrite <- H6. lia. }
    destruct (Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0)) eqn:Heq.
    + cbn iota. lia.
    + exfalso. apply Z.ltb_ge in Heq. lia.
Qed.

