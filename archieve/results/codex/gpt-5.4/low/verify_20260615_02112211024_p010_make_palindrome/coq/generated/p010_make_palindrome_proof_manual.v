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
From SimpleC.EE.CAV.verify_20260615_02112211024_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p010_make_palindrome.
Require Import SimpleC.EE.CAV.verify_20260615_02112211024_p010_make_palindrome.p010_make_palindrome_local.
Require Import SimpleC.EE.CAV.verify_20260615_02112211024_p010_make_palindrome.p010_make_palindrome_manual_helpers.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof. exact helper_proof_of_is_pal_suffix_entail_wit_2. Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof. exact helper_proof_of_is_pal_suffix_return_wit_1. Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof. exact helper_proof_of_is_pal_suffix_return_wit_2. Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof. exact helper_proof_of_is_pal_suffix_return_wit_3. Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof. exact helper_proof_of_p010_make_palindrome_safety_wit_14. Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Proof. exact helper_proof_of_p010_make_palindrome_safety_wit_16. Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Proof. exact helper_proof_of_p010_make_palindrome_safety_wit_18. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_1. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2 : p010_make_palindrome_entail_wit_2.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_2. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_3_1. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_3_2. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4_1 : p010_make_palindrome_entail_wit_4_1.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_4_1. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4_2 : p010_make_palindrome_entail_wit_4_2.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_4_2. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_5. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6_1 : p010_make_palindrome_entail_wit_6_1.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_6_1. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6_2 : p010_make_palindrome_entail_wit_6_2.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_6_2. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_7. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_8_1 : p010_make_palindrome_entail_wit_8_1.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_8_1. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_8_2 : p010_make_palindrome_entail_wit_8_2.
Proof. exact helper_proof_of_p010_make_palindrome_entail_wit_8_2. Qed.

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof. exact helper_proof_of_p010_make_palindrome_return_wit_1. Qed.

Lemma proof_of_p010_make_palindrome_return_wit_2 : p010_make_palindrome_return_wit_2.
Proof. exact helper_proof_of_p010_make_palindrome_return_wit_2. Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof. exact helper_proof_of_p010_make_palindrome_partial_solve_wit_2_pure. Qed.
