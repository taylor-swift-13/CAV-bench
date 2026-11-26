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
From SimpleC.EE.CAV.verify_20260609_00150530491_p009_rolling_max Require Import p009_rolling_max_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_safety_wit_4 : p009_rolling_max_safety_wit_4.
Proof.
  intros out_size_pre out_pre numbers_size_pre lv max i.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p Hgt.
  all: Intros_p Hlt.
  all: Intros_p H0.
  all: Intros_p Hle.
  all: Intros_p Hmax.
  all: prop_apply IntArray.seg_shape_length_range.
  all: Intros_p Hlen.
  all: rewrite sizeof_int in Hlen.
  all: entailer!.
  replace Int.max_unsigned with 4294967295 in Hlen by reflexivity.
  lia.
Qed.

Lemma proof_of_p009_rolling_max_safety_wit_5 : p009_rolling_max_safety_wit_5.
Proof.
  intros out_size_pre out_pre numbers_size_pre lv max i.
  repeat (split_pure_spatial || split_pures).
  all: Intros_p Hleq.
  all: Intros_p Hlt.
  all: Intros_p H0.
  all: Intros_p Hle.
  all: Intros_p Hmax.
  all: prop_apply IntArray.seg_shape_length_range.
  all: Intros_p Hlen.
  all: rewrite sizeof_int in Hlen.
  all: entailer!.
  replace Int.max_unsigned with 4294967295 in Hlen by reflexivity.
  lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_length.
  Intros_p Hlen.
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite IntArray.seg_shape_empty.
  entailer!.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  normalize.
  sep_apply_l_atomic (IntArray.seg_shape_single out_pre i (running_max_val (INT_MIN) (sublist 0 (i + 1) lv))).
  normalize.
  cancel.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  normalize.
  sep_apply_l_atomic (IntArray.seg_shape_single out_pre i (running_max_val (INT_MIN) (sublist 0 (i + 1) lv))).
  normalize.
  cancel.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  Exists (rolling_max_f INT_MIN lv).
  entailer!.
Qed.
