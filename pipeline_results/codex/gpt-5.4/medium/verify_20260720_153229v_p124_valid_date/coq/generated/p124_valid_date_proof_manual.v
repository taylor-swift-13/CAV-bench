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
From SimpleC.EE.CAV.verify_20260720_153229v_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p124_valid_date.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (n + 1 ) (app (l) ((cons (0) (nil))))).
  - split_pures.
    + dump_pre_spatial.
      right.
      split.
      * intro Hvalid.
        unfold valid_date_string in Hvalid.
        destruct l as [|a0 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a1 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a2 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a3 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a4 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a5 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a6 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a7 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a8 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a9 l]; simpl in Hvalid; try contradiction.
        destruct l as [|a10 l]; simpl in Hvalid; try contradiction.
        assert (Hlen10 : Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil) = 10) by reflexivity.
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end.
        lia.
      * reflexivity.
Qed.
