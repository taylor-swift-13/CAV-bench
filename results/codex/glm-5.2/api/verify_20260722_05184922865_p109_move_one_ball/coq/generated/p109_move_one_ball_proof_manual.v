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
From SimpleC.EE.CAV.verify_20260722_05184922865_p109_move_one_ball Require Import p109_move_one_ball_goal.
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
  split_pures.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => pose proof H as Hdir end.
    unfold descents_int_range in Hdir.
    destruct Hdir as [Hrange1 [Hrange2 _]].
    specialize (Hrange1 i).
    assert (Hilt : 1 <= i < Zlength input_l) by lia.
    apply Hrange1 in Hilt.
    unfold count_descents_prefix in *.
    lia.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => pose proof H as Hdir end.
    unfold descents_int_range in Hdir.
    destruct Hdir as [Hrange1 [Hrange2 _]].
    specialize (Hrange1 i).
    assert (Hilt : 1 <= i < Zlength input_l) by lia.
    apply Hrange1 in Hilt.
    unfold count_descents_prefix in *.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_safety_wit_12 : p109_move_one_ball_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => pose proof H as Hdir end.
    unfold descents_int_range in Hdir.
    destruct Hdir as [_ [Hcyc_range _]].
    unfold cyclic_descents in Hcyc_range.
    assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { apply Z.ltb_lt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
    rewrite Hcond in Hcyc_range. simpl in Hcyc_range.
    assert (Hi : i = Zlength input_l) by lia.
    match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
    lia.
  - dump_pre_spatial.
    match goal with H : descents_int_range input_l |- _ => pose proof H as Hdir end.
    unfold descents_int_range in Hdir.
    destruct Hdir as [_ [Hcyc_range _]].
    unfold cyclic_descents in Hcyc_range.
    assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
    { apply Z.ltb_lt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
    rewrite Hcond in Hcyc_range. simpl in Hcyc_range.
    assert (Hi : i = Zlength input_l) by lia.
    match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
    lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_1 : p109_move_one_ball_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_1 : p109_move_one_ball_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hstep : count_descents_prefix (i + 1) input_l =
        count_descents_prefix i input_l + (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0)).
      { unfold count_descents_prefix.
        rewrite Z2Nat.inj_add by lia.
        replace (Z.to_nat 1) with 1%nat by reflexivity.
        rewrite Nat.add_1_r.
        destruct (Z.to_nat i) eqn:Hn.
        * exfalso. assert (Hle : 0 <= i) by lia.
          pose proof (Z2Nat.id i Hle) as Hid. rewrite Hn in Hid. simpl in Hid. lia.
        * cbn [count_descents_prefix_nat].
          assert (Hzi : Z.of_nat (S n) = i) by (rewrite <- Hn; apply Z2Nat.id; lia).
          rewrite Hzi. reflexivity. }
      match goal with Hnum : num = _ |- _ => rewrite Hnum end.
      rewrite Hstep.
      assert (Hcond : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = true)
        by (apply Z.ltb_lt; assumption).
      rewrite Hcond. simpl. lia.
Qed.

Lemma proof_of_p109_move_one_ball_entail_wit_2_2 : p109_move_one_ball_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hstep : count_descents_prefix (i + 1) input_l =
        count_descents_prefix i input_l + (if Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) then 1 else 0)).
      { unfold count_descents_prefix.
        rewrite Z2Nat.inj_add by lia.
        replace (Z.to_nat 1) with 1%nat by reflexivity.
        rewrite Nat.add_1_r.
        destruct (Z.to_nat i) eqn:Hn.
        * exfalso. assert (Hle : 0 <= i) by lia.
          pose proof (Z2Nat.id i Hle) as Hid. rewrite Hn in Hid. simpl in Hid. lia.
        * cbn [count_descents_prefix_nat].
          assert (Hzi : Z.of_nat (S n) = i) by (rewrite <- Hn; apply Z2Nat.id; lia).
          rewrite Hzi. reflexivity. }
      match goal with Hnum : num = _ |- _ => rewrite Hnum end.
      rewrite Hstep.
      assert (Hcond : Z.ltb (Znth i input_l 0) (Znth (i - 1) input_l 0) = false)
        by (apply Z.ltb_nlt; lia).
      rewrite Hcond. simpl. lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_1 : p109_move_one_ball_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. right. split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      unfold cyclic_descents.
      assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
      { apply Z.ltb_nlt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
      rewrite Hcond. simpl.
      match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_2 : p109_move_one_ball_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. right. split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      unfold cyclic_descents.
      assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      { apply Z.ltb_lt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
      rewrite Hcond. simpl.
      match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_3 : p109_move_one_ball_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. left. split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      unfold cyclic_descents.
      assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = false).
      { apply Z.ltb_nlt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
      rewrite Hcond. simpl.
      match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
      lia.
Qed.

Lemma proof_of_p109_move_one_ball_return_wit_4 : p109_move_one_ball_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_109_spec. left. split.
    + reflexivity.
    + assert (Hi : i = Zlength input_l) by lia.
      unfold cyclic_descents.
      assert (Hcond : Z.ltb (Znth 0 input_l 0) (Znth (Zlength input_l - 1) input_l 0) = true).
      { apply Z.ltb_lt. match goal with H : arr_size_pre = Zlength input_l |- _ => rewrite <- H end. lia. }
      rewrite Hcond. simpl.
      match goal with Hnum : num = count_descents_prefix i input_l |- _ => rewrite Hi in Hnum end.
      lia.
Qed.
