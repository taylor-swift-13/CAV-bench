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
From SimpleC.EE.CAV.verify_20260705_20434624462_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.verify_20260705_20434624462_p101_words_string Require Import p101_words_string_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.CAV.verify_20260705_20434624462_p101_words_string.deps.p101_words_string.
Local Open Scope sac.

Lemma proof_of_words_string_safety_wit_43_split_goal_1 : words_string_safety_wit_43_split_goal_1.
Proof.
  pre_process.
  unfold split_scan_state_101 in PreH19.
  destruct PreH19 as [Hbounds _].
  change (naive_C_Rules.string_length str_l) with (string_length str_l) in Hbounds.
  destruct Hbounds as [_ Hi].
  rewrite <- PreH3 in Hi.
  entailer!.
Qed.

Lemma proof_of_words_string_safety_wit_43_split_goal_2 : words_string_safety_wit_43_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_words_string_safety_wit_43 : words_string_safety_wit_43.
Proof.
  left.
  pre_process.
  unfold split_scan_state_101 in PreH19.
  destruct PreH19 as [Hbounds _].
  change (naive_C_Rules.string_length str_l) with (string_length str_l) in Hbounds.
  destruct Hbounds as [_ Hi].
  rewrite <- PreH3 in Hi.
  entailer!.
Qed.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof.
  left.
  pre_process.
  exists (@nil Z).
  exists (@nil (list Z)).
  entailer!.
  - apply split_scan_state_101_initial.
  - apply words_rows_heap_101_nil.
Qed.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
  unfold word_payload_101.
  replace (start + 0) with start by lia.
  apply sublist_nil.
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  right.
  pre_process.
  Exists output_rows_2.
  entailer!.
  unfold word_payload_101.
  replace (start + 0) with start by lia.
  apply sublist_nil.
  lia.
Qed.

Lemma proof_of_words_string_entail_wit_2_3 : words_string_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_2_4 : words_string_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_1 : words_string_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_2 : words_string_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_3 : words_string_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_4 : words_string_entail_wit_5_4.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_5 : words_string_entail_wit_5_5.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_6 : words_string_entail_wit_5_6.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_7 : words_string_entail_wit_5_7.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_8 : words_string_entail_wit_5_8.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_5_9 : words_string_entail_wit_5_9.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_6_1 : words_string_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_6_2 : words_string_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_8 : words_string_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_words_string_entail_wit_9_3 : words_string_entail_wit_9_3.
Proof. Admitted. 

Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof. Admitted. 

Lemma proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Proof. Admitted. 
