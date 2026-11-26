Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_21113631985_p023_strlen Require Import p023_strlen_goal.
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
  assert (Hi_lt : i < n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; auto.
    assert (i = n) by lia.
    subst i.
    exfalso.
    apply H.
    rewrite <- H2.
    rewrite app_Znth2 by lia.
    replace (Zlength l - Zlength l) with 0 by lia.
    reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; auto.
    + dump_pre_spatial.
      intros k Hk.
      unfold problem_23_pre in H5.
      apply H5.
      lia.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_23_pre in H5.
      intros k Hk.
      apply H5.
      lia.
    + dump_pre_spatial.
      destruct (Z_lt_ge_dec i n) as [Hi | Hi]; [| lia].
      exfalso.
      unfold problem_23_pre in H5.
      specialize (H5 i).
      assert (0 <= i < Zlength l) by lia.
      specialize (H5 H7).
      rewrite app_Znth1 in H by lia.
      contradiction.
    + dump_pre_spatial.
      assert (i = n).
      { destruct (Z_lt_ge_dec i n) as [Hi | Hi]; [| lia].
        exfalso.
        unfold problem_23_pre in H5.
        specialize (H5 i).
        assert (0 <= i < Zlength l) by lia.
        specialize (H5 H7).
        rewrite app_Znth1 in H by lia.
        contradiction. }
      unfold problem_23_spec.
      lia.
Qed.
