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
From SimpleC.EE.CAV.verify_20260615_10480612861_p023_strlen Require Import p023_strlen_goal.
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
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + assert (Hi_lt : i < n).
      {
        destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; [exact Hlt |].
        assert (i = n) by lia.
        subst i.
        rewrite app_Znth2 in H by (rewrite H3; lia).
        rewrite H3 in H.
        replace (n - n) with 0 in H by lia.
        simpl in H.
        exfalso.
        apply H.
        reflexivity.
      }
      rewrite app_Znth1 in H by (rewrite H3; lia).
      exact H.
    + apply H6.
      lia.
  - assert (Hi_lt : i < n).
    {
      destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; [exact Hlt |].
      assert (i = n) by lia.
      subst i.
      rewrite app_Znth2 in H by (rewrite H3; lia).
      rewrite H3 in H.
      replace (n - n) with 0 in H by lia.
      simpl in H.
      exfalso.
      apply H.
      reflexivity.
    }
    lia.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n).
  {
    destruct (Z_lt_ge_dec i n) as [Hlt | Hge].
    - unfold problem_23_pre in H0.
      specialize (H0 i).
      assert (Znth i l 0 <> 0) by (apply H0; lia).
      rewrite app_Znth1 in H by (rewrite H3; lia).
      congruence.
    - lia.
  }
  subst i.
  unfold problem_23_spec.
  entailer!.
Qed.
