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
From SimpleC.EE.CAV.verify_20260719_02135422468_p023_strlen Require Import p023_strlen_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p023_strlen.
Local Open Scope sac.

Lemma proof_of_p023_strlen_entail_wit_2 : p023_strlen_entail_wit_2.
Proof.
  pre_process.
  assert (i_lt_n : i < n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; auto.
    assert (i = n) by lia.
    subst i.
    exfalso.
    apply H.
    rewrite app_Znth2 by lia.
    replace (n - Zlength l) with 0 by lia.
    simpl.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k.
        rewrite app_Znth1 in H by lia.
        exact H.
      * apply H5; lia.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (i_eq_n : i = n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge].
    - exfalso.
      rewrite app_Znth1 in H by lia.
      unfold problem_23_pre in H4.
      assert (Hi_range : 0 <= i < Zlength l) by lia.
      apply H4 in Hi_range.
      apply Hi_range.
      exact H.
    - lia. }
  unfold derivable1.
  intros m Hfull.
  unfold problem_23_spec.
  unfold andp.
  split; [| split; [| split]].
  - intros k Hk.
    apply H4.
    rewrite H3.
    exact Hk.
  - exact i_eq_n.
  - rewrite i_eq_n.
    rewrite H3.
    reflexivity.
  - exact Hfull.
Qed.