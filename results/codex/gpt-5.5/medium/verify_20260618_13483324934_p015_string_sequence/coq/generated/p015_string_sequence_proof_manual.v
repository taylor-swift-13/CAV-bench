Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Recdef.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_13483324934_p015_string_sequence Require Import p015_string_sequence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Local Open Scope sac.

Lemma proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Proof.
  pre_process.
  prop_apply (store_int_range (&( "cap" )) cap).
  Intros_p Hcap_range.
  assert (Hk_nonneg : 0 <= k).
  { subst k. apply Zlength_nonneg. }
  unfold base_count_state in H11.
  destruct H11 as [_ [Hdigits_nonneg _]].
  split_pures.
  - dump_pre_spatial.
    replace Int.max_signed with 2147483647 in Hcap_range by reflexivity.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Proof.
  pre_process.
  Exists (48 :: nil).
  sep_apply_l_atomic (CharArray.seg_single retval 0 48).
  sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
  replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
  replace (1 - 0) with 1 by lia.
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel (CharArray.full retval 1 (48 :: nil)).
    cancel (CharArray.undef_seg retval 1 ((12 * (n_pre + 1)) + 1)).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      replace 1 with (0 + 1) by lia.
      apply Z.add_le_mono_r. exact H0.
    + dump_pre_spatial. apply Z.le_refl.
    + dump_pre_spatial. apply Z.le_refl.
    + dump_pre_spatial. apply Z.le_refl.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite Zlength_cons, Zlength_nil.
      reflexivity.
    + dump_pre_spatial.
      replace (12 * (n_pre + 1) + 1) with (12 * n_pre + 13) by ring.
      assert (0 <= 12 * n_pre).
      { apply Z.mul_nonneg_nonneg; lia. }
      lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Proof.
  pre_process.
  Exists prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full out0 k prefix_2).
    cancel (CharArray.undef_seg out0 k cap).
  - split_pures; dump_pre_spatial; try subst; try assumption; try reflexivity; try lia.
    unfold base_count_state.
    repeat split; try lia.
Qed.
