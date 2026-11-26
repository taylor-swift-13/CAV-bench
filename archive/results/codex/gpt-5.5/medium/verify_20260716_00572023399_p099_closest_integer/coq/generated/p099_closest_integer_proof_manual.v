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
From SimpleC.EE.CAV.verify_20260716_00572023399_p099_closest_integer Require Import p099_closest_integer_goal.
From SimpleC.EE.CAV.verify_20260716_00572023399_p099_closest_integer Require Import p099_closest_integer_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p099_closest_integer.
Local Open Scope sac.

Lemma proof_of_closest_integer_safety_wit_1 : closest_integer_safety_wit_1.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2 : closest_integer_safety_wit_2.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4 : closest_integer_safety_wit_4.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6 : closest_integer_safety_wit_6.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9 : closest_integer_safety_wit_9.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12 : closest_integer_safety_wit_12.
Proof.
  left; pre_process; split_pures; dump_pre_spatial;
    unfold problem_99_pre_ratio in *; lia.
Qed.

Lemma proof_of_closest_integer_return_wit_1 : closest_integer_return_wit_1.
Proof.
  left; pre_process.
  assert (Hspec :
    problem_99_spec_ratio numerator_pre denominator_pre
      (numerator_pre ÷ denominator_pre)).
  {
    unfold problem_99_spec_ratio, round_away_99.
    destruct (0 <? (numerator_pre % (denominator_pre))) eqn:Hpos.
    - apply Z.ltb_lt in Hpos. nia.
    - apply Z.ltb_ge in Hpos.
      destruct ((numerator_pre % (denominator_pre)) <? 0) eqn:Hneg.
      + apply Z.ltb_lt in Hneg. nia.
      + reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_2 : closest_integer_return_wit_2.
Proof.
  left; pre_process.
  assert (Hspec :
    problem_99_spec_ratio numerator_pre denominator_pre
      (numerator_pre ÷ denominator_pre)).
  {
    unfold problem_99_spec_ratio, round_away_99.
    destruct (0 <? (numerator_pre % (denominator_pre))) eqn:Hpos.
    - apply Z.ltb_lt in Hpos. nia.
    - destruct ((numerator_pre % (denominator_pre)) <? 0) eqn:Hneg.
      + destruct (denominator_pre <=? -2 * (numerator_pre % (denominator_pre))) eqn:Hround.
        * apply Z.leb_le in Hround. nia.
        * reflexivity.
      + apply Z.ltb_ge in Hneg. nia.
  }
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_3 : closest_integer_return_wit_3.
Proof.
  left; pre_process.
  assert (Hspec :
    problem_99_spec_ratio numerator_pre denominator_pre
      ((numerator_pre ÷ denominator_pre) - 1)).
  {
    unfold problem_99_spec_ratio, round_away_99.
    destruct (0 <? (numerator_pre % (denominator_pre))) eqn:Hpos.
    - apply Z.ltb_lt in Hpos. nia.
    - destruct ((numerator_pre % (denominator_pre)) <? 0) eqn:Hneg.
      + destruct (denominator_pre <=? -2 * (numerator_pre % (denominator_pre))) eqn:Hround.
        * reflexivity.
        * apply Z.leb_gt in Hround. nia.
      + apply Z.ltb_ge in Hneg. nia.
  }
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_4 : closest_integer_return_wit_4.
Proof.
  left; pre_process.
  assert (Hspec :
    problem_99_spec_ratio numerator_pre denominator_pre
      (numerator_pre ÷ denominator_pre)).
  {
    unfold problem_99_spec_ratio, round_away_99.
    destruct (0 <? (numerator_pre % (denominator_pre))) eqn:Hpos.
    - destruct (denominator_pre <=? 2 * (numerator_pre % (denominator_pre))) eqn:Hround.
      + apply Z.leb_le in Hround. nia.
      + reflexivity.
    - apply Z.ltb_ge in Hpos. nia.
  }
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_5 : closest_integer_return_wit_5.
Proof.
  left; pre_process.
  assert (Hspec :
    problem_99_spec_ratio numerator_pre denominator_pre
      ((numerator_pre ÷ denominator_pre) + 1)).
  {
    unfold problem_99_spec_ratio, round_away_99.
    destruct (0 <? (numerator_pre % (denominator_pre))) eqn:Hpos.
    - destruct (denominator_pre <=? 2 * (numerator_pre % (denominator_pre))) eqn:Hround.
      + reflexivity.
      + apply Z.leb_gt in Hround. nia.
    - apply Z.ltb_ge in Hpos. nia.
  }
  entailer!.
Qed.
