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
From SimpleC.EE.CAV.verify_20260626_22290125207_p028_concatenate Require Import p028_concatenate_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

Lemma proof_of_concatenate_safety_wit_1_manual : concatenate_safety_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_2_manual : concatenate_safety_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_3_manual : concatenate_safety_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_4_manual : concatenate_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_5_manual : concatenate_safety_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_6_manual : concatenate_safety_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_7_manual : concatenate_safety_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_8_manual : concatenate_safety_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_10_manual : concatenate_safety_wit_10.
Proof.
  pre_process.
  prop_apply (store_int_range (&("strings_size")) strings_size_pre).
  Intros HsizeM.
  change Int.min_signed with (-2147483648) in H.
  change Int.max_signed with (2147483647) in H.
  assert (Hi1 : i + 1 <= strings_size_pre) by lia.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply (Z.le_trans (i + 1) strings_size_pre 2147483647).
    + exact Hi1.
    + exact (proj2 H).
  - apply derivable1s_coq_prop_r.
    lia.
Qed.

Lemma proof_of_concatenate_safety_wit_11_manual : concatenate_safety_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_safety_wit_12_manual : concatenate_safety_wit_12.
Proof.
  pre_process.
  prop_apply (store_int_range (&("total")) total).
  Intros HtotalM.
  change Int.min_signed with (-2147483648) in H.
  change Int.max_signed with (2147483647) in H.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply Z.lt_le_incl in PreH11.
    eapply Z.le_trans; [exact PreH11 | exact (proj2 H)].
  - apply derivable1s_coq_prop_r.
    lia.
Qed.

Lemma proof_of_concatenate_safety_wit_13_manual : concatenate_safety_wit_13.
Proof.
  pre_process.
  prop_apply (store_int_range (&("strings_size")) strings_size_pre).
  Intros HsizeM.
  change Int.min_signed with (-2147483648) in H.
  change Int.max_signed with (2147483647) in H.
  assert (Hi1 : i + 1 <= strings_size_pre) by lia.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    apply (Z.le_trans (i + 1) strings_size_pre 2147483647).
    + exact Hi1.
    + exact (proj2 H).
  - apply derivable1s_coq_prop_r.
    lia.
Qed.

Lemma proof_of_concatenate_safety_wit_14_manual : concatenate_safety_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_entail_wit_6_manual : concatenate_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_entail_wit_14_manual : concatenate_entail_wit_14.
Proof.
  pre_process.
  Exists out_l_2.
  entailer!.
Qed.

Lemma proof_of_concatenate_return_wit_1_manual : concatenate_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  entailer!.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_1_manual : concatenate_partial_solve_wit_1.
Proof.
  intros Hp.
  pre_process.
  entailer!.
  unfold string_length.
  pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))).
  lia.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_2_pure_manual : concatenate_partial_solve_wit_2_pure.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_partial_solve_wit_2_manual : concatenate_partial_solve_wit_2.
Proof.
  intros Hp.
  pre_process.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_3_manual : concatenate_partial_solve_wit_3.
Proof.
  intros Hp.
  pre_process.
  pose proof PreH12 as Hcopy.
  unfold copy_prefix_state_28 in Hcopy.
  destruct Hcopy as [_ [_ Hklen]].
  assert (0 <= k).
  {
    rewrite Hklen.
    apply Zlength_nonneg.
  }
  entailer!.
  unfold string_length.
  pose proof (Zlength_nonneg (row_payload_z_28 (Znth i rows nil))).
  lia.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_4_pure_manual : concatenate_partial_solve_wit_4_pure.
Proof. pre_process. Qed.

Lemma proof_of_concatenate_partial_solve_wit_4_manual : concatenate_partial_solve_wit_4.
Proof.
  intros Hp.
  pre_process.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_5_manual : concatenate_partial_solve_wit_5.
Proof.
  pre_process.
  pose proof PreH4 as Hcopy.
  unfold copy_prefix_state_28 in Hcopy.
  destruct Hcopy as [_ [_ Hklen]].
  assert (0 <= k_v).
  {
    rewrite Hklen.
    apply Zlength_nonneg.
  }
  entailer!.
  sep_apply (CharArray.undef_seg_split_to_undef_missing_i out_v k_v k_v total_v).
  - cancel.
  - rewrite PreH5.
    split.
    + apply Z.le_refl.
    + lia.
Qed.
