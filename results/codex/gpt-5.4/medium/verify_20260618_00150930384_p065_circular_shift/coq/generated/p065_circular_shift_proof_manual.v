Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_00150930384_p065_circular_shift Require Import p065_circular_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Require Import base_conversion_lib.
Require Import p065_circular_shift.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Lemma proof_of_p065_circular_shift_safety_wit_23 : p065_circular_shift_safety_wit_23.
Proof.
  unfold p065_circular_shift_safety_wit_23.
  intros.
  Intros.
  pose proof (Z.rem_bound_pos tmp 10 H4 ltac:(lia)) as Hrem.
  split_pures.
  - dump_pre_spatial.
    destruct Hrem as [_ Hrem].
    lia.
  - dump_pre_spatial.
    destruct Hrem as [Hrem _].
    lia.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_1 : p065_circular_shift_entail_wit_1.
Proof.
  unfold p065_circular_shift_entail_wit_1.
  intros.
  Intros.
  unfold base_count_state.
  entailer!.
Qed.
