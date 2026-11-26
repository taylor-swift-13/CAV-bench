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
From SimpleC.EE.CAV.verify_20260712_20582824397_p147_get_matrix_triples Require Import p147_get_matrix_triples_goal.
From SimpleC.EE.CAV.verify_20260712_20582824397_p147_get_matrix_triples Require Import p147_get_matrix_triples_proof_auto.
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

Lemma proof_of_get_matrix_triples_safety_wit_26 : get_matrix_triples_safety_wit_26.
Proof.
  pre_process.
  assert (count + 1 <= 2147483647).
  { apply (total_triples_bound n_pre count i j k); auto; lia. }
  entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_1 : get_matrix_triples_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_get_matrix_triples_entail_wit_2 : get_matrix_triples_entail_wit_2.
Proof.
  pre_process. rewrite PreH11. rewrite triples_j_147_i1.
  split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_3 : get_matrix_triples_entail_wit_3.
Proof.
  pre_process. rewrite PreH11. rewrite triples_k_147_j1.
  split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_4_1 : get_matrix_triples_entail_wit_4_1.
Proof.
  pre_process. rewrite PreH12.
  rewrite triples_k_147_step by lia.
  rewrite (triple_good_bool_true i j k PreH1).
  split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_4_2 : get_matrix_triples_entail_wit_4_2.
Proof.
  pre_process. rewrite PreH12.
  rewrite triples_k_147_step by lia.
  rewrite (triple_good_bool_false i j k PreH1).
  split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_5 : get_matrix_triples_entail_wit_5.
Proof.
  pre_process. assert (k = n_pre + 1) by lia. subst k.
  assert (count = triples_i_147 n_pre i + triples_j_147 n_pre i (j + 1)) as Hcount.
  { rewrite PreH11. rewrite <- Z.add_assoc.
    rewrite <- triples_j_147_step by lia. reflexivity. }
  rewrite Hcount. split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_6 : get_matrix_triples_entail_wit_6.
Proof.
  pre_process. assert (j = n_pre + 1) by lia. subst j.
  assert (count = triples_i_147 n_pre (i + 1)) as Hcount.
  { rewrite PreH11. rewrite <- triples_i_147_step by lia. reflexivity. }
  rewrite Hcount. split_pure_spatial. all: try entailer!.
Qed.

Lemma proof_of_get_matrix_triples_return_wit_1 : get_matrix_triples_return_wit_1.
Proof. Admitted.
