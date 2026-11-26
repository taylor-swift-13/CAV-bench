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
From SimpleC.EE.CAV.verify_20260717_14323226543_p099_closest_integer Require Import p099_closest_integer_goal.
From SimpleC.EE.CAV.verify_20260717_14323226543_p099_closest_integer Require Import p099_closest_integer_proof_auto.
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
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2 : closest_integer_safety_wit_2.
Proof.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH1.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4 : closest_integer_safety_wit_4.
Proof.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH2.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH2.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6 : closest_integer_safety_wit_6.
Proof.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9 : closest_integer_safety_wit_9.
Proof.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH3.
    lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12 : closest_integer_safety_wit_12.
Proof.
  left.
  intros.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH4.
    lia.
  - dump_pre_spatial.
    unfold problem_99_pre_ratio in PreH4.
    lia.
Qed.

Lemma proof_of_closest_integer_return_wit_1 : closest_integer_return_wit_1.
Proof.
  left.
  intros.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  assert (Z.rem numerator_pre denominator_pre = 0) by lia.
  rewrite H.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_2 : closest_integer_return_wit_2.
Proof.
  left.
  intros.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? Z.rem numerator_pre denominator_pre) = false) by (apply Z.ltb_ge; lia).
  assert ((Z.rem numerator_pre denominator_pre <? 0) = true) by (apply Z.ltb_lt; lia).
  assert ((denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) = false) by (apply Z.leb_gt; lia).
  rewrite H, H0, H1.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_3 : closest_integer_return_wit_3.
Proof.
  left.
  intros.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? Z.rem numerator_pre denominator_pre) = false) by (apply Z.ltb_ge; lia).
  assert ((Z.rem numerator_pre denominator_pre <? 0) = true) by (apply Z.ltb_lt; lia).
  assert ((denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre) = true) by (apply Z.leb_le; lia).
  rewrite H, H0, H1.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_4 : closest_integer_return_wit_4.
Proof.
  left.
  intros.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? Z.rem numerator_pre denominator_pre) = true) by (apply Z.ltb_lt; lia).
  assert ((denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) = false) by (apply Z.leb_gt; lia).
  rewrite H, H0.
  reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_5 : closest_integer_return_wit_5.
Proof.
  left.
  intros.
  pre_process.
  entailer!.
  unfold problem_99_spec_ratio, round_away_99.
  assert ((0 <? Z.rem numerator_pre denominator_pre) = true) by (apply Z.ltb_lt; lia).
  assert ((denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre) = true) by (apply Z.leb_le; lia).
  rewrite H, H0.
  reflexivity.
Qed.
