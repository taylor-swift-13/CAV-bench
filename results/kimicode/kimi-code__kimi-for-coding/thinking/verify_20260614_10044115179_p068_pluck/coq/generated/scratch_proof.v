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
From SimpleC.EE.CAV.verify_20260614_10044115179_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Left.
  Exists 0 0 0.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia; try (apply pluck_state_init; auto).
Qed.
