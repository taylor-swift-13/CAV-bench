Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List. Import ListNotations.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_0924393135_p017_parse_music Require Import p017_parse_music_goal p017_parse_music_lib.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p017_parse_music.
Local Open Scope sac.

Lemma probe : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process.
  Exists prefix_l_2 sz_2.
  Intros.
  try (lazymatch goal with H : Zlength l = len |- _ => idtac "FOUND" H end).
  try (idtac "NOT FOUND").
  all: admit.
Admitted.
