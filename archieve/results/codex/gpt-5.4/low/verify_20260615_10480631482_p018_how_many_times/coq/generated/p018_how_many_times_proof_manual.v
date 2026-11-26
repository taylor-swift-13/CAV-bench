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
From SimpleC.EE.CAV.verify_20260615_10480631482_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260615_10480631482_p018_how_many_times.ascii_range_stub.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_22 : p018_how_many_times_safety_wit_22.
Proof.
  pre_process.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    unfold count_matches_upto, count_matches_upto_nat.
    reflexivity.
Qed.
