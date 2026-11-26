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
From SimpleC.EE.CAV.verify_20260716_1436297280_p099_closest_integer Require Import p099_closest_integer_goal.
From SimpleC.EE.CAV.verify_20260716_1436297280_p099_closest_integer Require Import p099_closest_integer_proof_auto.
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
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_2 : closest_integer_safety_wit_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_4 : closest_integer_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_6 : closest_integer_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_9 : closest_integer_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_safety_wit_12 : closest_integer_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
  - dump_pre_spatial. unfold problem_99_pre_ratio in *. lia.
Qed.

Lemma proof_of_closest_integer_return_wit_1 : closest_integer_return_wit_1.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_99_spec_ratio, round_away_99 in *;
       assert (H1 : 0 <? Z.rem numerator_pre denominator_pre = false) by (apply Z.ltb_ge; lia);
       assert (H2 : Z.rem numerator_pre denominator_pre <? 0 = false) by (apply Z.ltb_ge; lia);
       rewrite H1, H2; simpl; reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_2 : closest_integer_return_wit_2.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_99_spec_ratio, round_away_99 in *;
       assert (H1 : 0 <? Z.rem numerator_pre denominator_pre = false) by (apply Z.ltb_ge; lia);
       assert (H2 : Z.rem numerator_pre denominator_pre <? 0 = true) by (apply Z.ltb_lt; lia);
       assert (H3 : denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre = false) by (apply Z.leb_gt; lia);
       rewrite H1, H2, H3; simpl; reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_3 : closest_integer_return_wit_3.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_99_spec_ratio, round_away_99 in *;
       assert (H1 : 0 <? Z.rem numerator_pre denominator_pre = false) by (apply Z.ltb_ge; lia);
       assert (H2 : Z.rem numerator_pre denominator_pre <? 0 = true) by (apply Z.ltb_lt; lia);
       assert (H3 : denominator_pre <=? -2 * Z.rem numerator_pre denominator_pre = true) by (apply Z.leb_le; lia);
       rewrite H1, H2, H3; simpl; reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_4 : closest_integer_return_wit_4.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_99_spec_ratio, round_away_99 in *;
       assert (H1 : 0 <? Z.rem numerator_pre denominator_pre = true) by (apply Z.ltb_lt; lia);
       assert (H3 : denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre = false) by (apply Z.leb_gt; lia);
       rewrite H1, H3; simpl; reflexivity.
Qed.

Lemma proof_of_closest_integer_return_wit_5 : closest_integer_return_wit_5.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_99_spec_ratio, round_away_99 in *;
       assert (H1 : 0 <? Z.rem numerator_pre denominator_pre = true) by (apply Z.ltb_lt; lia);
       assert (H3 : denominator_pre <=? 2 * Z.rem numerator_pre denominator_pre = true) by (apply Z.leb_le; lia);
       rewrite H1, H3; simpl; reflexivity.
Qed.
