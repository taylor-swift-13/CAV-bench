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
From SimpleC.EE.CAV.verify_20260719_13341121779_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p080_is_happy.
Local Open Scope sac.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of. simpl.
      left. lia.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of. simpl.
      right. exists 0.
      split; [lia | split]; [lia | left]; unfold Znth in *; simpl in *; assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of. simpl.
      right. exists (i - 2).
      split; [lia | split]; [lia | right]; right; simpl; auto.
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of. simpl.
      right. exists (i - 2).
      split; [lia | split]; [lia | right]; left; simpl; auto.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec, bool_of. simpl.
      split.
      { lia. }
      intros j H_j0 H_j2_lt.
      assert (H_i_eq_len : i = len) by lia.
      subst i.
      unfold happy_prefix in H6.
      assert (H_j2_range : 2 <= j + 2 < len) by lia.
      apply H6 in H_j2_range.
      unfold happy_window_end in H_j2_range.
      destruct H_j2_range as [H_neq1 [H_neq2 H_neq3]].
      replace (j + 2 - 1) with (j + 1) in H_neq1 by lia.
      replace (j + 2 - 2) with j in H_neq2 by lia.
      replace (j + 2 - 1) with (j + 1) in H_neq3 by lia.
      replace (j + 2 - 2) with j in H_neq3 by lia.
      split.
      { symmetry. assumption. }
      split.
      { symmetry. assumption. }
      { symmetry. assumption. }
Qed.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    rewrite H1.
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k H_range.
      exfalso. lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      simpl; auto.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold happy_prefix.
      intros k H_range.
      unfold happy_window_end.
      assert (H_k_lt_i : k < i \/ k = i) by lia.
      destruct H_k_lt_i as [H_k_lt | H_k_eq].
      * unfold happy_prefix in H9.
        apply H9.
        lia.
      * subst k.
        simpl; auto.
    + dump_pre_spatial.
      unfold happy_adjacent.
      simpl; auto.
Qed.