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
From SimpleC.EE.CAV.proof_20260717_09092631592_p099_closest_integer Require Import p099_closest_integer_goal.
From SimpleC.EE.CAV.proof_20260717_09092631592_p099_closest_integer Require Import p099_closest_integer_proof_auto.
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
  left.
  pre_process.
  entailer!.
  - unfold problem_99_pre_ratio in PreH1.
    intro Hzero; lia.
  - unfold problem_99_pre_ratio in PreH1.
    right; intro Hminus1; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2 : closest_integer_safety_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - unfold problem_99_pre_ratio in PreH1.
    intro Hzero; lia.
  - unfold problem_99_pre_ratio in PreH1.
    right; intro Hminus1; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4 : closest_integer_safety_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  all: unfold problem_99_pre_ratio in PreH2; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6 : closest_integer_safety_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  all: unfold problem_99_pre_ratio in PreH3; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9 : closest_integer_safety_wit_9.
Proof.
  left.
  pre_process.
  entailer!.
  all: unfold problem_99_pre_ratio in PreH3; lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12 : closest_integer_safety_wit_12.
Proof.
  left.
  pre_process.
  entailer!.
  all: unfold problem_99_pre_ratio in PreH4; lia.
Qed.

Lemma proof_of_closest_integer_return_wit_1 : closest_integer_return_wit_1.
Proof.
  left.
  pre_process.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((numerator_pre % ( denominator_pre )) = 0) by lia.
  rewrite H.
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_2 : closest_integer_return_wit_2.
Proof.
  left.
  pre_process.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? (numerator_pre % ( denominator_pre ))) = false).
  { apply Z.ltb_ge. lia. }
  assert ((((numerator_pre % ( denominator_pre ))) <? 0) = true).
  { apply Z.ltb_lt. lia. }
  assert ((denominator_pre <=? (-2) * (numerator_pre % ( denominator_pre ))) = false).
  { apply Z.leb_gt. lia. }
  rewrite H, H0, H1.
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_3 : closest_integer_return_wit_3.
Proof.
  left.
  pre_process.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? (numerator_pre % ( denominator_pre ))) = false).
  { apply Z.ltb_ge. lia. }
  assert ((((numerator_pre % ( denominator_pre ))) <? 0) = true).
  { apply Z.ltb_lt. lia. }
  assert ((denominator_pre <=? (-2) * (numerator_pre % ( denominator_pre ))) = true).
  { apply Z.leb_le. lia. }
  rewrite H, H0, H1.
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_4 : closest_integer_return_wit_4.
Proof.
  left.
  pre_process.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? (numerator_pre % ( denominator_pre ))) = true).
  { apply Z.ltb_lt. lia. }
  assert ((denominator_pre <=? 2 * (numerator_pre % ( denominator_pre ))) = false).
  { apply Z.leb_gt. lia. }
  rewrite H, H0.
  entailer!.
Qed.

Lemma proof_of_closest_integer_return_wit_5 : closest_integer_return_wit_5.
Proof.
  left.
  pre_process.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? (numerator_pre % ( denominator_pre ))) = true).
  { apply Z.ltb_lt. lia. }
  assert ((denominator_pre <=? 2 * (numerator_pre % ( denominator_pre ))) = true).
  { apply Z.leb_le. lia. }
  rewrite H, H0.
  entailer!.
Qed.
