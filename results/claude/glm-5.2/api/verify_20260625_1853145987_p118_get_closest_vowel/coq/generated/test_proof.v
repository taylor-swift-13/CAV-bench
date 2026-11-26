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
From SimpleC.EE.CAV.verify_20260625_1853145987_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p118_get_closest_vowel.
Local Open Scope sac.

Lemma test : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  Exists (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil) 1.
  split_pure_spatial.
  - replace ((0 + 1) + 1) with 2 by reflexivity.
    replace (1 + 1) with 2 by reflexivity.
    rewrite (CharArray.undef_seg_empty retval 2).
    match goal with |- ?G => idtac "SPATIAL:" G end.
Admitted.
