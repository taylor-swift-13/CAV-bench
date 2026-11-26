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
From SimpleC.EE.CAV.verify_20260624_12063126404_p023_strlen Require Import p023_strlen_goal.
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
  assert (Hi_lt_n : i < n).
  {
    destruct (Z_lt_ge_dec i n) as [Hi_lt | Hi_ge].
    - exact Hi_lt.
    - assert (i = n) by lia.
      subst i.
      rewrite <- H4 in H.
      rewrite app_Znth2 in H by lia.
      rewrite Zminus_diag in H.
      simpl in H.
      contradiction H; reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      intros k [Hk_nonneg Hk_lt_succ].
      destruct (Z_lt_ge_dec k i) as [Hk_lt_i | Hk_ge_i].
      * apply H6; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
        exact H.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq_n : i = n).
  {
    destruct (Z_lt_ge_dec i n) as [Hi_lt | Hi_ge].
    - unfold problem_23_pre in H5.
      assert (Znth i l 0 <> 0) as Hnz.
      {
        apply H5.
        lia.
      }
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      contradiction.
    - lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk_range.
      unfold problem_23_pre in H5.
      apply H5.
      lia.
    + dump_pre_spatial.
      exact Hi_eq_n.
    + dump_pre_spatial.
      unfold problem_23_spec.
      lia.
Qed.
