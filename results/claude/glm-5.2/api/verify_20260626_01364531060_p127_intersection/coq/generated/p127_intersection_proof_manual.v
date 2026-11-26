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
From SimpleC.EE.CAV.verify_20260626_01364531060_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Lemma inter_len_bound : forall i1 i2,
  interval_int_range i1 -> interval_int_range i2 ->
  -2000000000 <= inter_len i1 i2 <= 2000000000.
Proof.
  intros i1 i2 H1 H2. unfold interval_int_range in *.
  destruct H1 as [_ H1b]. destruct H2 as [_ H2b].
  unfold inter_len, inter_end, inter_start.
  assert (HA1 : -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply H1b; lia).
  assert (HA2 : -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply H1b; lia).
  assert (HB1 : -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply H2b; lia).
  assert (HB2 : -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply H2b; lia).
  lia.
Qed.

Ltac get_bounds :=
  match goal with
  | H1 : interval_int_range ?i1, H2 : interval_int_range ?i2 |- _ =>
    unfold interval_int_range in H1, H2;
    destruct H1 as [_ H1b]; destruct H2 as [_ H2b];
    assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply H1b; lia);
    assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply H1b; lia);
    assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply H2b; lia);
    assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply H2b; lia)
  end.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof. unfold p127_intersection_safety_wit_5. intros; pre_process; entailer!. all: get_bounds; lia. Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof. unfold p127_intersection_safety_wit_6. intros; pre_process; entailer!. all: get_bounds; lia. Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof. unfold p127_intersection_safety_wit_7. intros; pre_process; entailer!. all: get_bounds; lia. Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof. unfold p127_intersection_safety_wit_8. intros; pre_process; entailer!. all: get_bounds; lia. Qed.

Lemma proof_of_p127_intersection_safety_wit_12 : p127_intersection_safety_wit_12.
Proof.
  unfold p127_intersection_safety_wit_12. intros; pre_process; entailer!.
  match goal with H1 : interval_int_range ?i1, H2 : interval_int_range ?i2 |- _ =>
    pose proof (inter_len_bound i1 i2 H1 H2) as Hb end.
  get_bounds; nia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_16 : p127_intersection_safety_wit_16.
Proof.
  unfold p127_intersection_safety_wit_16. intros; pre_process; entailer!.
  match goal with H1 : interval_int_range ?i1, H2 : interval_int_range ?i2 |- _ =>
    pose proof (inter_len_bound i1 i2 H1 H2) as Hb end.
  get_bounds; nia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_3 : p127_intersection_entail_wit_3.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_4 : p127_intersection_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_5 : p127_intersection_entail_wit_5.
Proof. Admitted.

Lemma proof_of_p127_intersection_entail_wit_6 : p127_intersection_entail_wit_6.
Proof. Admitted.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof. Admitted.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof. Admitted.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof. Admitted.
