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
From SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max Require Import p158_find_max_goal.
From SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max Require Import p158_find_max_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max.string_lib.
Require Import SimpleC.EE.CAV.verify_20260626_2035289308_p158_find_max.p158_find_max_case.
Local Open Scope sac.

Lemma proof_of_find_max_safety_wit_27 : find_max_safety_wit_27.
Proof.
  left.
  intros.
  entailer!.
  - unfold count_scan_state_158 in PreH17.
    lia.
  - pose proof (rows_well_formed_158_row rows words_size_pre i PreH5 ltac:(lia))
      as Hrow_info.
    destruct Hrow_info as [_ [_ [_ [Hprefix [_ Hlen]]]]].
    unfold count_scan_state_158 in PreH17.
    destruct PreH17 as [_ [_ [_ Hunique]]].
    rewrite Hunique.
    rewrite Hlen in PreH10.
    specialize (Hprefix j).
    assert (0 <= j <= string_length (row_payload_z_158 (Znth i rows nil))) by lia.
    specialize (Hprefix H).
    lia.
Qed.

Lemma proof_of_find_max_safety_wit_36 : find_max_safety_wit_36.
Proof.
  unfold find_max_safety_wit_36.
  intros.
  entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  pre_process_default.
  Exists (replace_Znth k 0 seen_l_2).
  entailer!.
  apply reset_prefix_state_158_step; auto; lia.
Qed.
Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  unfold find_max_entail_wit_2.
  intros.
  entailer!.
  eapply reset_prefix_state_158_step; eauto; lia.
Qed.
Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  pre_process_default.
  subst.
  Exists seen_l_2 row_ptr.
  entailer!.
  rewrite (proj1 PreH18). lia.
Qed.
Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  pre_process_default.
  Exists seen_l_2.
  entailer!.
  apply reset_prefix_state_158_initial; auto.
Qed.
Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  pre_process_default.
  Exists (replace_Znth k 0 seen_l_2).
  entailer!.
  apply reset_prefix_state_158_step; auto; lia.
Qed.
Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_9_1 : find_max_entail_wit_9_1.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_9_2 : find_max_entail_wit_9_2.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_13 : find_max_entail_wit_13.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_14_1 : find_max_entail_wit_14_1.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_14_2 : find_max_entail_wit_14_2.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_14_3 : find_max_entail_wit_14_3.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_14_4 : find_max_entail_wit_14_4.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_14_5 : find_max_entail_wit_14_5.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_15 : find_max_entail_wit_15.
Proof. pre_process. entailer!. Qed.
Lemma proof_of_find_max_entail_wit_16 : find_max_entail_wit_16.
Proof. pre_process. entailer!. Qed.

Lemma proof_of_find_max_partial_solve_wit_5_pure : find_max_partial_solve_wit_5_pure.
Proof. pre_process. entailer!. Qed.

Lemma proof_of_find_max_partial_solve_wit_8_pure : find_max_partial_solve_wit_8_pure.
Proof. pre_process. entailer!. Qed.
