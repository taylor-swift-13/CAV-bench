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
From SimpleC.EE.CAV.verify_20260712_13472232761_p147_get_matrix_triples Require Import p147_get_matrix_triples_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p147_get_matrix_triples.
Local Open Scope sac.

Lemma proof_of_get_matrix_triples_safety_wit_8 : get_matrix_triples_safety_wit_8.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_9 : get_matrix_triples_safety_wit_9.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_10 : get_matrix_triples_safety_wit_10.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_11 : get_matrix_triples_safety_wit_11.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_12 : get_matrix_triples_safety_wit_12.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_13 : get_matrix_triples_safety_wit_13.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_14 : get_matrix_triples_safety_wit_14.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_15 : get_matrix_triples_safety_wit_15.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_16 : get_matrix_triples_safety_wit_16.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_17 : get_matrix_triples_safety_wit_17.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_18 : get_matrix_triples_safety_wit_18.
Proof.
  left; intros; entailer!; nia.
Qed.

Lemma proof_of_get_matrix_triples_safety_wit_24 : get_matrix_triples_safety_wit_24.
Proof.
Admitted.

Lemma proof_of_get_matrix_triples_entail_wit_1 : get_matrix_triples_entail_wit_1.
Proof.
  left; intros; entailer!;
    try (unfold triples_i_147, triples_i_aux_147; simpl; lia).
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_2 : get_matrix_triples_entail_wit_2.
Proof.
  left; intros; entailer!;
    try (unfold triples_j_147, triples_j_aux_147;
         replace (i + 1 - (i + 1)) with 0 by lia;
         simpl; lia).
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_3 : get_matrix_triples_entail_wit_3.
Proof.
  left; intros; entailer!;
    try (unfold triples_k_147, triples_k_aux_147;
         replace (j + 1 - (j + 1)) with 0 by lia;
         simpl; lia).
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_4_1 : get_matrix_triples_entail_wit_4_1.
Proof.
  left; intros; entailer!.
  unfold triples_k_147 in PreH11.
  unfold triples_k_147.
  assert (Hnonneg : 0 <= k - (j + 1)) by lia.
  replace (k + 1 - (j + 1)) with (k - (j + 1) + 1) by lia.
  rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat (k - (j + 1)) + 1)%nat with (S (Z.to_nat (k - (j + 1)))).
  simpl.
  rewrite PreH11.
  replace (j + 1 + Z.of_nat (Z.to_nat (k - (j + 1)))) with k.
  unfold triple_good_bool_147, triple_value_147.
  match goal with
  | |- context [Z.eqb ?r 0] =>
      assert (Hr0 : r = 0) by exact PreH1;
      rewrite Hr0; cbn
  end.
  lia.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_4_2 : get_matrix_triples_entail_wit_4_2.
Proof.
  left; intros; entailer!.
  unfold triples_k_147 in PreH11.
  unfold triples_k_147.
  assert (Hnonneg : 0 <= k - (j + 1)) by lia.
  replace (k + 1 - (j + 1)) with (k - (j + 1) + 1) by lia.
  rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat (k - (j + 1)) + 1)%nat with (S (Z.to_nat (k - (j + 1)))).
  simpl.
  rewrite PreH11.
  replace (j + 1 + Z.of_nat (Z.to_nat (k - (j + 1)))) with k.
  unfold triple_good_bool_147, triple_value_147.
  match goal with
  | |- context [Z.eqb ?r 0] =>
      destruct (Z.eqb r 0) eqn:Heqb;
      [apply Z.eqb_eq in Heqb; exfalso; apply PreH1; exact Heqb
      |apply Z.eqb_neq in Heqb; cbn]
  end.
  lia.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_5 : get_matrix_triples_entail_wit_5.
Proof.
  left; intros; entailer!.
  assert (Hk : k = n_pre + 1) by lia.
  subst k.
  unfold triples_j_147.
  replace (j + 1 - (i + 1)) with (j - i + 1) by lia.
  assert (Hji : 0 <= j - i) by lia.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  rewrite PreH10.
  unfold triples_k_147.
  replace (n_pre + 1 - (j + 1)) with (n_pre - j) by lia.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_entail_wit_6 : get_matrix_triples_entail_wit_6.
Proof.
  left; intros; entailer!.
  assert (Hj : j = n_pre + 1) by lia.
  subst j.
  unfold triples_i_147.
  replace (i + 1 - 1) with i by lia.
  assert (Hi : 0 <= i - 1) by lia.
  replace i with ((i - 1) + 1) at 2 by lia.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  rewrite PreH8.
  unfold triples_j_147.
  replace (n_pre + 1 - (i + 1)) with (n_pre - i) by lia.
  lia.
Qed.

Lemma proof_of_get_matrix_triples_return_wit_1 : get_matrix_triples_return_wit_1.
Proof.
Admitted.
