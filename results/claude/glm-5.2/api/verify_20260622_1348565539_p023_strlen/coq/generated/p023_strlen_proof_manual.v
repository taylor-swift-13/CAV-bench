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
From SimpleC.EE.CAV.verify_20260622_1348565539_p023_strlen Require Import p023_strlen_goal.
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
  assert (Hlt : i < n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; auto.
    assert (i = n) by lia. subst i.
    exfalso. apply H.
    rewrite app_Znth2 by lia.
    replace (n - Zlength l) with 0 by lia.
    simpl. reflexivity. }
  entailer!.
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Heq : i = n).
  { destruct (Z_lt_ge_dec i n) as [Hlt | Hge]; [exfalso | lia].
    rewrite app_Znth1 in H by lia.
    specialize (H6 i ltac:(lia)).
    apply H6. exact H. }
  subst i.
  unfold problem_23_spec.
  entailer!.
Qed.
