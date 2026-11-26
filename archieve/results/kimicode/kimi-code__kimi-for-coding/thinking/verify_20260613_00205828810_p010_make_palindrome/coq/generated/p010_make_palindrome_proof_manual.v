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
From SimpleC.EE.CAV.verify_20260613_00205828810_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260613_00205828810_p010_make_palindrome.deps.p010_make_palindrome.
Require Import SimpleC.EE.CAV.verify_20260613_00205828810_p010_make_palindrome.deps.string_bridge.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_1 : is_pal_suffix_entail_wit_1.
Proof. pre_process. unfold pal_suffix. entailer!. all: try lia. Qed. 

Lemma proof_of_is_pal_suffix_entail_wit_3 : is_pal_suffix_entail_wit_3.
Proof. pre_process. unfold pal_suffix. entailer!.
- intros [H13 H14].
  assert (Heq1: start + (i - start) = i) by lia.
  assert (Heq2: n - 1 - (i - start) = j) by lia.
  assert (Hk1: 0 <= i - start < Zlength l - start) by lia.
  assert (Hk2: i - start < Zlength l - start - 1 - (i - start)) by lia.
  specialize (H14 (i - start) Hk1 Hk2).
  rewrite Heq1, Heq2 in H14.
  rewrite app_Znth1 in H; try lia. rewrite app_Znth1 in H; try lia.
  contradiction.
+ rewrite app_Znth1 in H; try lia. rewrite app_Znth1 in H; try lia. exact H.
Qed. 

Lemma proof_of_is_pal_suffix_entail_wit_4 : is_pal_suffix_entail_wit_4.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_is_pal_suffix_entail_wit_5 : is_pal_suffix_entail_wit_5.
Proof. pre_process. unfold pal_suffix. entailer!. all: try lia. Qed. 

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof. pre_process. left. unfold pal_suffix. entailer!. all: try lia. Qed. 

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof. pre_process. right. unfold pal_suffix. entailer!. all: try lia. Qed. 

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof. pre_process. left. unfold pal_suffix. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Proof. pre_process. right. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof. pre_process. right. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof. pre_process. entailer!. all: try lia. try (simpl; lia). Qed. 

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof. pre_process. entailer!. all: try lia. try (simpl; lia). Qed. 

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof. pre_process. entailer!. all: try lia. Qed. 

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof. pre_process. entailer!. all: try lia. Qed. 

