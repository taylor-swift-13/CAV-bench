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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p010_make_palindrome_goal.

Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s_pre (n + 1) (app l (cons 0 nil))).
  Intros.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + intros k_2 Hk.
      apply H10.
      exact Hk.
    + rewrite app_Znth1 in H by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
      rewrite app_Znth1 in H by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
      exact H.
Qed.
