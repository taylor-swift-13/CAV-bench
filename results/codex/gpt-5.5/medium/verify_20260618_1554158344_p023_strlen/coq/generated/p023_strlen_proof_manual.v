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
From SimpleC.EE.CAV.verify_20260618_1554158344_p023_strlen Require Import p023_strlen_goal.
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
  Exists l0_2 m_2.
  assert (i < m_2).
  {
    destruct (Z.eq_dec i m_2) as [Hi | Hi].
    - subst i.
      rewrite H6 in H.
      rewrite app_Znth2 in H by lia.
      rewrite Zminus_diag in H.
      simpl in H.
      contradiction.
    - lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (m_2 + 1) (l0_2 ++ 0 :: nil)).
  - split_pures; try dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (i = m).
  {
    destruct (Z_lt_ge_dec i m) as [Hi | Hi].
    - assert (Hnz : Znth i l0 0 <> 0).
      { apply H7. lia. }
      rewrite app_Znth1 in H by lia.
      contradiction.
    - lia.
  }
  subst i.
  subst m.
  subst l0.
  unfold problem_23_spec.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
  - split_pures; try dump_pre_spatial; try lia.
    + unfold problem_23_pre in H7.
      intros k Hk.
      apply H7.
      lia.
Qed.
