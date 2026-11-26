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
From SimpleC.EE.CAV.verify_20260718_12010721164_p099_closest_integer Require Import p099_closest_integer_goal.
From SimpleC.EE.CAV.verify_20260718_12010721164_p099_closest_integer Require Import p099_closest_integer_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p099_closest_integer.
Local Open Scope sac.

Lemma proof_of_closest_integer_safety_wit_1_split_goal_1 : closest_integer_safety_wit_1_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_1_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH1.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_1_split_goal_2 : closest_integer_safety_wit_1_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_1_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH1.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_1 : closest_integer_safety_wit_1.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2_split_goal_1 : closest_integer_safety_wit_2_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_2_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH1.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2_split_goal_2 : closest_integer_safety_wit_2_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_2_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH1.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2 : closest_integer_safety_wit_2.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4_split_goal_1 : closest_integer_safety_wit_4_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_4_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH2.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4_split_goal_2 : closest_integer_safety_wit_4_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_4_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH2.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4 : closest_integer_safety_wit_4.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH2.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH2.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6_split_goal_1 : closest_integer_safety_wit_6_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_6_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH3.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6_split_goal_2 : closest_integer_safety_wit_6_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_6_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH3.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6 : closest_integer_safety_wit_6.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9_split_goal_1 : closest_integer_safety_wit_9_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_9_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH3.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9_split_goal_2 : closest_integer_safety_wit_9_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_9_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH3.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9 : closest_integer_safety_wit_9.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12_split_goal_1 : closest_integer_safety_wit_12_split_goal_1.
Proof.
  unfold closest_integer_safety_wit_12_split_goal_1.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH4.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12_split_goal_2 : closest_integer_safety_wit_12_split_goal_2.
Proof.
  unfold closest_integer_safety_wit_12_split_goal_2.
  intros.
  dump_pre_spatial.
  unfold problem_99_pre_ratio in PreH4.
  lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12 : closest_integer_safety_wit_12.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH4.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH4.
    lia.
Qed.

Lemma proof_of_closest_integer_return_wit_1_split_goal_1 : closest_integer_return_wit_1_split_goal_1.
Proof.
  unfold closest_integer_return_wit_1_split_goal_1.
  intros.
  unfold problem_99_spec_ratio, round_away_99.
  unfold problem_99_pre_ratio in PreH3.
  replace (Z.rem numerator_pre denominator_pre) with 0 by lia.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_1 : closest_integer_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  unfold problem_99_pre_ratio in PreH3.
  replace (Z.rem numerator_pre denominator_pre) with 0 by lia.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_2_split_goal_1 : closest_integer_return_wit_2_split_goal_1.
Proof.
  unfold closest_integer_return_wit_2_split_goal_1.
  intros.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos. lia.
  - destruct (Z.rem numerator_pre denominator_pre <? 0) eqn:Hneg.
    + apply Z.ltb_lt in Hneg.
      destruct (denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
      * apply Z.leb_le in Hcmp. lia.
      * reflexivity.
    + apply Z.ltb_ge in Hneg. lia.
  Qed.

Lemma proof_of_closest_integer_return_wit_2 : closest_integer_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos. lia.
  - destruct (Z.rem numerator_pre denominator_pre <? 0) eqn:Hneg.
    + apply Z.ltb_lt in Hneg.
      destruct (denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
      * apply Z.leb_le in Hcmp. lia.
      * reflexivity.
    + apply Z.ltb_ge in Hneg. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_3_split_goal_1 : closest_integer_return_wit_3_split_goal_1.
Proof.
  unfold closest_integer_return_wit_3_split_goal_1.
  intros.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos. lia.
  - destruct (Z.rem numerator_pre denominator_pre <? 0) eqn:Hneg.
    + apply Z.ltb_lt in Hneg.
      destruct (denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
      * reflexivity.
      * apply Z.leb_gt in Hcmp. lia.
    + apply Z.ltb_ge in Hneg. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_3 : closest_integer_return_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos. lia.
  - destruct (Z.rem numerator_pre denominator_pre <? 0) eqn:Hneg.
    + apply Z.ltb_lt in Hneg.
      destruct (denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
      * reflexivity.
      * apply Z.leb_gt in Hcmp. lia.
    + apply Z.ltb_ge in Hneg. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_4_split_goal_1 : closest_integer_return_wit_4_split_goal_1.
Proof.
  unfold closest_integer_return_wit_4_split_goal_1.
  intros.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    destruct (denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
    + apply Z.leb_le in Hcmp. lia.
    + reflexivity.
  - apply Z.ltb_ge in Hpos. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_4 : closest_integer_return_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    destruct (denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
    + apply Z.leb_le in Hcmp. lia.
    + reflexivity.
  - apply Z.ltb_ge in Hpos. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_5_split_goal_1 : closest_integer_return_wit_5_split_goal_1.
Proof.
  unfold closest_integer_return_wit_5_split_goal_1.
  intros.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    destruct (denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
    + reflexivity.
    + apply Z.leb_gt in Hcmp. lia.
  - apply Z.ltb_ge in Hpos. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_5 : closest_integer_return_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  destruct (0 <? Z.rem numerator_pre denominator_pre) eqn:Hpos.
  - apply Z.ltb_lt in Hpos.
    destruct (denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) eqn:Hcmp.
    + reflexivity.
    + apply Z.leb_gt in Hcmp. lia.
  - apply Z.ltb_ge in Hpos. lia.
Qed.
