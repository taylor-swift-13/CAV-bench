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
From SimpleC.EE.CAV.verify_20260720_190705v_p154_cycpattern_check Require Import p154_cycpattern_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p154_cycpattern_check.
Local Open Scope sac.

Lemma proof_of_p154_cycpattern_check_return_wit_1 : p154_cycpattern_check_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold CycpatternCheckRet, CycpatternCheckSpec.
  left.
  split.
  - lia.
  - right.
    exists witness.
    split; [lia|].
    match goal with
    | Hrot : RotationOccursAtShift la lb witness |- RotationOccursAtShift la lb witness => exact Hrot
    end.
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_2 : p154_cycpattern_check_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold CycpatternCheckRet, CycpatternCheckSpec.
  right.
  split.
  - lia.
  - intros Hspec.
    destruct Hspec as [Hempty | [shift [Hshift Hocc]]].
    + lia.
    + unfold RotationOccursAtShift in Hocc.
      destruct Hocc as [pos [Hpos [Hbound _]]].
      lia.
Qed.

Lemma proof_of_p154_cycpattern_check_return_wit_3 : p154_cycpattern_check_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold CycpatternCheckRet, CycpatternCheckSpec.
  left.
  split.
  - lia.
  - left.
    lia.
Qed.
