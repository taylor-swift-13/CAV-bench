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
From SimpleC.EE.CAV.verify_20260628_0612184058_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260628_0612184058_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_1 : check_dict_case_safety_wit_37_split_goal_1.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_2 : check_dict_case_safety_wit_37_split_goal_2.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof.
  pre_process.
  split_pures.
  - apply proof_of_check_dict_case_safety_wit_37_split_goal_1; auto.
  - apply proof_of_check_dict_case_safety_wit_37_split_goal_2; auto.
Qed. 

Lemma proof_of_check_dict_case_safety_wit_38_split_goal_1 : check_dict_case_safety_wit_38_split_goal_1.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_38_split_goal_2 : check_dict_case_safety_wit_38_split_goal_2.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_38 : check_dict_case_safety_wit_38.
Proof.
  pre_process.
  split_pures.
  - apply proof_of_check_dict_case_safety_wit_38_split_goal_1; auto.
  - apply proof_of_check_dict_case_safety_wit_38_split_goal_2; auto.
Qed. 

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_1 : check_dict_case_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z,
    scanned_char_z, scanned_position_z.
  entailer!.
  repeat split; try lia.
  - intros r j [[Hr1 Hr2] [[Hrk Hj] | [Hrk Hij]]].
    lia.
  - split; intros H.
    + lia.
    + destruct H as (r & j & [[Hr1 Hr2] [[Hrk Hj] | [Hrk Hij]] & _]); lia.
  - split; intros H.
    + lia.
    + destruct H as (r & j & [[Hr1 Hr2] [[Hrk Hj] | [Hrk Hij]] & _]); lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  apply proof_of_check_dict_case_entail_wit_2_split_goal_1; auto.
Qed. 

Lemma proof_of_check_dict_case_entail_wit_3_split_goal_1 : check_dict_case_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_3_split_goal_spatial : check_dict_case_entail_wit_3_split_goal_spatial.
Proof.
  pre_process.
  subst row_ptr.
  cancel.
Qed.

Lemma proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - split_pures; [dump_pre_spatial; auto |].
    apply proof_of_check_dict_case_entail_wit_3_split_goal_1; auto.
  - apply proof_of_check_dict_case_entail_wit_3_split_goal_spatial; auto.
Qed. 

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  unfold rows_well_formed_z in PreH3.
  destruct PreH3 as [Hlen Hrows].
  specialize (Hrows k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  apply proof_of_check_dict_case_entail_wit_4_split_goal_1; auto.
Qed. 

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : check_dict_case_entail_wit_5_1_split_goal_1.
Proof.
  pre_process.
  unfold invalid_char_seen_z, payload_index_z, letter_char_z, upper_char_z, lower_char_z.
  entailer!.
  split; [lia|].
  split; [lia|].
  intros [Hup | Hlow]; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_2 : check_dict_case_entail_wit_5_1_split_goal_2.
Proof.
  pre_process.
  unfold rows_well_formed_z in PreH10.
  destruct PreH10 as [_ Hrows].
  specialize (Hrows k ltac:(lia)).
  destruct Hrows as [_ [_ Hnz]].
  assert (Hi_lt : i < Zlength (Znth k rows nil) - 1).
  { destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)).
    - subst i. exfalso. apply PreH5. rewrite Hnz by lia. lia.
    - lia. }
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Proof.
  pre_process.
  entailer!.
  - apply proof_of_check_dict_case_entail_wit_5_1_split_goal_1; auto.
  - apply proof_of_check_dict_case_entail_wit_5_1_split_goal_2; auto.
Qed. 

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : check_dict_case_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_2 : check_dict_case_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_1 : check_dict_case_entail_wit_5_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_2 : check_dict_case_entail_wit_5_3_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3 : check_dict_case_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_1 : check_dict_case_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_2 : check_dict_case_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_1 : check_dict_case_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_2 : check_dict_case_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_2 : check_dict_case_entail_wit_7_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_2 : check_dict_case_entail_wit_7_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_8_split_goal_1 : check_dict_case_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_split_goal_spatial : check_dict_case_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8 : check_dict_case_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_1 : check_dict_case_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_10 : check_dict_case_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof. Admitted. 
