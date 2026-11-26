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
From SimpleC.EE.CAV.verify_20260616_01430815084_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import p140_fix_spaces.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  unfold p140_fix_spaces_entail_wit_1.
  pre_process.
  rewrite logic_equiv_orp_assoc.
  rewrite logic_equiv_orp_assoc.
  Right. Right. Right.
  unfold fix_spaces_pending, fix_spaces_prefix, fix_spaces_state.
  simpl.
  subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; simpl; try lia; try reflexivity; auto.
Qed.
