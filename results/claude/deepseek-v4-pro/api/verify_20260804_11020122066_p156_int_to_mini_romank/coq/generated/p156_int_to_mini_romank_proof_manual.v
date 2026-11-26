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
From SimpleC.EE.CAV.verify_20260804_11020122066_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Ltac solve_return_wit :=
  pre_process_default;
  entailer!;
  try lia;
  try cancel;
  try entailer!;
  try normalize;
  try (split_pure_spatial; [dump_pre_spatial; lia | cancel]);
  try (split_pure_spatial; [dump_pre_spatial; lia | entailer!; cancel]).

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof. solve_return_wit. Admitted.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_return_wit_2 : p156_int_to_mini_romank_return_wit_2.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_3_pure : p156_int_to_mini_romank_partial_solve_wit_3_pure.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_4_pure : p156_int_to_mini_romank_partial_solve_wit_4_pure.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_5_pure : p156_int_to_mini_romank_partial_solve_wit_5_pure.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_6_pure : p156_int_to_mini_romank_partial_solve_wit_6_pure.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_7_pure : p156_int_to_mini_romank_partial_solve_wit_7_pure.
Proof. solve_return_wit. Admitted.

Lemma proof_of_p156_int_to_mini_romank_partial_solve_wit_8_pure : p156_int_to_mini_romank_partial_solve_wit_8_pure.
Proof. solve_return_wit. Admitted.