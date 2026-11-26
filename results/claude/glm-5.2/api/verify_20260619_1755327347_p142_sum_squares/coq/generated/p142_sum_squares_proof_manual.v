Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260619_1755327347_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process. entailer!.
  - destruct H5 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H8.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with true in Hrange by (symmetry; apply Z.eqb_eq; assumption).
    simpl in Hrange. lia.
  - destruct H5 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H8.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with true in Hrange by (symmetry; apply Z.eqb_eq; assumption).
    simpl in Hrange. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process. entailer!.
  - destruct H5 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). destruct Hrange as [[Hsq_min Hsq_max] _]. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process. entailer!.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H9.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    replace (Z.eqb (Z.rem i 4) 0) with true in Hrange by (symmetry; apply Z.eqb_eq; assumption).
    simpl in Hrange. lia.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H9.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    replace (Z.eqb (Z.rem i 4) 0) with true in Hrange by (symmetry; apply Z.eqb_eq; assumption).
    simpl in Hrange. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process. entailer!.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). destruct Hrange as [_ [[Hcube_min Hcube_max] _]]. lia.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). destruct Hrange as [_ [[Hcube_min Hcube_max] _]]. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process. entailer!.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). destruct Hrange as [[Hsq_min Hsq_max] _]. lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process. entailer!.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H9.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    replace (Z.eqb (Z.rem i 4) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    simpl in Hrange. lia.
  - destruct H6 as [Hrange Hpref].
    specialize (Hrange i). assert (Hi_range: 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi_range). rewrite H9.
    unfold transformed_value in Hrange.
    replace (Z.eqb (Z.rem i 3) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    replace (Z.eqb (Z.rem i 4) 0) with false in Hrange by (symmetry; apply Z.eqb_neq; assumption).
    simpl in Hrange. lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process. entailer!.
  assert (Happend: forall (l: list Z) (x start: Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  { induction l; intros; simpl.
    - change (Zlength (@nil Z)) with 0. replace (start + 0) with start by lia. lia.
    - rewrite IHl. rewrite Zlength_cons.
      replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      lia. }
  rewrite H8. unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite sublist_single with (d:=0) by lia.
  rewrite Happend. rewrite Zlength_sublist0 by lia.
  replace (0 + i) with i by lia.
  unfold transformed_value.
  replace (Z.eqb (Z.rem i 3) 0) with true by (symmetry; apply Z.eqb_eq; assumption).
  lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process. entailer!.
  assert (Happend: forall (l: list Z) (x start: Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  { induction l; intros; simpl.
    - change (Zlength (@nil Z)) with 0. replace (start + 0) with start by lia. lia.
    - rewrite IHl. rewrite Zlength_cons.
      replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      lia. }
  rewrite H9. unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite sublist_single with (d:=0) by lia.
  rewrite Happend. rewrite Zlength_sublist0 by lia.
  replace (0 + i) with i by lia.
  unfold transformed_value.
  replace (Z.eqb (Z.rem i 3) 0) with false by (symmetry; apply Z.eqb_neq; assumption).
  replace (Z.eqb (Z.rem i 4) 0) with true by (symmetry; apply Z.eqb_eq; assumption).
  lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process. entailer!.
  assert (Happend: forall (l: list Z) (x start: Z),
    transformed_sum_from (l ++ x :: nil) start =
    transformed_sum_from l start + transformed_value (start + Zlength l) x).
  { induction l; intros; simpl.
    - change (Zlength (@nil Z)) with 0. replace (start + 0) with start by lia. lia.
    - rewrite IHl. rewrite Zlength_cons.
      replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
      replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
      lia. }
  rewrite H9. unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i + 1) i input_l) by lia.
  rewrite sublist_single with (d:=0) by lia.
  rewrite Happend. rewrite Zlength_sublist0 by lia.
  replace (0 + i) with i by lia.
  unfold transformed_value.
  replace (Z.eqb (Z.rem i 3) 0) with false by (symmetry; apply Z.eqb_neq; assumption).
  replace (Z.eqb (Z.rem i 4) 0) with false by (symmetry; apply Z.eqb_neq; assumption).
  lia.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process. entailer!.
  unfold problem_142_spec.
  rewrite H7.
  unfold transformed_prefix_sum.
  replace i with (Zlength input_l) by lia.
  rewrite sublist_self by reflexivity.
  reflexivity.
Qed.
