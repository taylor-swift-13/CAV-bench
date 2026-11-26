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
From SimpleC.EE.CAV.verify_20260712_13001621009_p147_get_matrix_triples Require Import p147_get_matrix_triples_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p147_get_matrix_triples.
Local Open Scope sac.

Lemma proof_of_get_matrix_triples_safety_wit_10 : get_matrix_triples_safety_wit_10.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_11 : get_matrix_triples_safety_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_12 : get_matrix_triples_safety_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_13 : get_matrix_triples_safety_wit_13.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_14 : get_matrix_triples_safety_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_15 : get_matrix_triples_safety_wit_15.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_16 : get_matrix_triples_safety_wit_16.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_17 : get_matrix_triples_safety_wit_17.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_18 : get_matrix_triples_safety_wit_18.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_19 : get_matrix_triples_safety_wit_19.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_safety_wit_20 : get_matrix_triples_safety_wit_20.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_entail_wit_1 : get_matrix_triples_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_entail_wit_2 : get_matrix_triples_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold triples_j_147.
  replace (i + 1 - (i + 1)) with 0 by lia.
  rewrite Z2Nat.inj_0.
  cbn.
  rewrite PreH7.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_3 : get_matrix_triples_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold triples_k_147.
  replace (j + 1 - (j + 1)) with 0 by lia.
  rewrite Z2Nat.inj_0.
  cbn.
  rewrite PreH9.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_5 : get_matrix_triples_entail_wit_5.
Proof.
  pre_process.
  entailer!.
  assert (k = n_pre + 1) by lia.
  subst k.
  exact PreH10.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_7 : get_matrix_triples_entail_wit_7.
Proof.
  pre_process.
  entailer!.
  assert (j = n_pre + 1) by lia.
  subst j.
  exact PreH9.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_9 : get_matrix_triples_entail_wit_9.
Proof.
  pre_process.
  entailer!.
  assert (i = n_pre + 1) by lia.
  subst i.
  exact PreH7.
Qed.
