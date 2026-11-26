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
From SimpleC.EE.CAV.verify_20260630_2217349318_p142_sum_squares Require Import p142_sum_squares_goal.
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
  pre_process.
  destruct H5 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [_ [_ Hstep]].
  assert (Htv : transformed_value i (Znth i input_l 0) =
                Znth i input_l 0 * Znth i input_l 0).
  { unfold transformed_value.
    rewrite H.
    reflexivity. }
  rewrite Htv in Hstep.
  split_pures; dump_pre_spatial; rewrite H8; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  destruct H5 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [Hsq _].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [_ [_ Hstep]].
  assert (Htv : transformed_value i (Znth i input_l 0) =
                (Znth i input_l 0 * Znth i input_l 0) * Znth i input_l 0).
  { unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
    - apply Z.eqb_eq in E3; lia.
    - rewrite H.
      reflexivity. }
  rewrite Htv in Hstep.
  split_pures; dump_pre_spatial; rewrite H9; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [_ [Hcube _]].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [Hsq _].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  destruct (Hrange i Hidx) as [_ [_ Hstep]].
  assert (Htv : transformed_value i (Znth i input_l 0) = Znth i input_l 0).
  { unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
    - apply Z.eqb_eq in E3; lia.
    - destruct (Z.eqb (Z.rem i 4) 0) eqn:E4.
      + apply Z.eqb_eq in E4; lia.
      + reflexivity. }
  rewrite Htv in Hstep.
  split_pures; dump_pre_spatial; rewrite H9; lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  assert (Hstep_prefix :
            transformed_prefix_sum (i + 1) input_l =
            transformed_prefix_sum i input_l +
            transformed_value i (Znth i input_l 0)).
  { unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    assert (Hsum_app : forall (l : list Z) (start x : Z),
              transformed_sum_from (l ++ x :: nil) start =
              transformed_sum_from l start + transformed_value (start + Zlength l) x).
    { induction l as [| a l IH]; intros start x; simpl.
      - rewrite Zlength_nil.
        replace (start + 0) with start by lia.
        ring.
      - rewrite IH.
        rewrite Zlength_cons.
        replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
        replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
        rewrite Z.add_assoc.
        reflexivity. }
    rewrite Hsum_app.
    rewrite Zlength_sublist0 by lia.
    replace (0 + i) with i by lia.
    ring. }
  assert (Htv : transformed_value i (Znth i input_l 0) =
                Znth i input_l 0 * Znth i input_l 0).
  { unfold transformed_value.
    rewrite H.
    reflexivity. }
  rewrite Htv in Hstep_prefix.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  assert (Hstep_prefix :
            transformed_prefix_sum (i + 1) input_l =
            transformed_prefix_sum i input_l +
            transformed_value i (Znth i input_l 0)).
  { unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    assert (Hsum_app : forall (l : list Z) (start x : Z),
              transformed_sum_from (l ++ x :: nil) start =
              transformed_sum_from l start + transformed_value (start + Zlength l) x).
    { induction l as [| a l IH]; intros start x; simpl.
      - rewrite Zlength_nil.
        replace (start + 0) with start by lia.
        ring.
      - rewrite IH.
        rewrite Zlength_cons.
        replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
        replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
        rewrite Z.add_assoc.
        reflexivity. }
    rewrite Hsum_app.
    rewrite Zlength_sublist0 by lia.
    replace (0 + i) with i by lia.
    ring. }
  assert (Htv : transformed_value i (Znth i input_l 0) =
                (Znth i input_l 0 * Znth i input_l 0) * Znth i input_l 0).
  { unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
    - apply Z.eqb_eq in E3; lia.
    - rewrite H.
      reflexivity. }
  rewrite Htv in Hstep_prefix.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hidx : 0 <= i < Zlength input_l) by lia.
  assert (Hstep_prefix :
            transformed_prefix_sum (i + 1) input_l =
            transformed_prefix_sum i input_l +
            transformed_value i (Znth i input_l 0)).
  { unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    assert (Hsum_app : forall (l : list Z) (start x : Z),
              transformed_sum_from (l ++ x :: nil) start =
              transformed_sum_from l start + transformed_value (start + Zlength l) x).
    { induction l as [| a l IH]; intros start x; simpl.
      - rewrite Zlength_nil.
        replace (start + 0) with start by lia.
        ring.
      - rewrite IH.
        rewrite Zlength_cons.
        replace (start + (1 + Zlength l)) with (start + 1 + Zlength l) by lia.
        replace (start + Z.succ (Zlength l)) with (start + 1 + Zlength l) by lia.
        rewrite Z.add_assoc.
        reflexivity. }
    rewrite Hsum_app.
    rewrite Zlength_sublist0 by lia.
    replace (0 + i) with i by lia.
    ring. }
  assert (Htv : transformed_value i (Znth i input_l 0) = Znth i input_l 0).
  { unfold transformed_value.
    destruct (Z.eqb (Z.rem i 3) 0) eqn:E3.
    - apply Z.eqb_eq in E3; lia.
    - destruct (Z.eqb (Z.rem i 4) 0) eqn:E4.
      + apply Z.eqb_eq in E4; lia.
      + reflexivity. }
  rewrite Htv in Hstep_prefix.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = Zlength input_l) by lia.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_142_spec.
    rewrite H7.
    unfold transformed_prefix_sum.
    rewrite Hi_eq.
    rewrite sublist_self by reflexivity.
    reflexivity.
Qed.
