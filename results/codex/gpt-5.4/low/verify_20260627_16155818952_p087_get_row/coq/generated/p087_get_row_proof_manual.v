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
From SimpleC.EE.CAV.verify_20260627_16155818952_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260627_16155818952_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

Lemma proof_of_get_row_safety_wit_3_split_goal_1 : get_row_safety_wit_3_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_3_split_goal_2 : get_row_safety_wit_3_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_6_split_goal_1 : get_row_safety_wit_6_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_6_split_goal_2 : get_row_safety_wit_6_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_7_split_goal_1 : get_row_safety_wit_7_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_7_split_goal_2 : get_row_safety_wit_7_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_16_split_goal_1 : get_row_safety_wit_16_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_16_split_goal_2 : get_row_safety_wit_16_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Proof. pre_process. Qed.

Lemma proof_of_get_row_safety_wit_18_split_goal_1 : get_row_safety_wit_18_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_18_split_goal_2 : get_row_safety_wit_18_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_1 : get_row_entail_wit_1_split_goal_1.
Proof. pre_process. exact PreH10. Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_2 : get_row_entail_wit_1_split_goal_2.
Proof. pre_process. apply total_cells_prefix_87_0. Qed.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_1 : get_row_entail_wit_2_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_2 : get_row_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  unfold total_cells_prefix_87 in *.
  rewrite firstn_length_le by lia.
  rewrite <- map_app.
  rewrite fold_left_app.
  simpl.
  lia.
Qed.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_1 : get_row_entail_wit_3_split_goal_1.
Proof. pre_process. exact PreH17. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_2 : get_row_entail_wit_3_split_goal_2.
Proof. pre_process. reflexivity. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_3 : get_row_entail_wit_3_split_goal_3.
Proof. pre_process. reflexivity. Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_4 : get_row_entail_wit_3_split_goal_4.
Proof. pre_process. lia. Qed.

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_get_row_entail_wit_4_split_goal_1 : get_row_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_2 : get_row_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_3 : get_row_entail_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_spatial : get_row_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_5_split_goal_1 : get_row_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_6_2_split_goal_1 : get_row_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_7_split_goal_1 : get_row_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_2 : get_row_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_3 : get_row_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_4 : get_row_entail_wit_7_split_goal_4.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_5 : get_row_entail_wit_7_split_goal_5.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_6 : get_row_entail_wit_7_split_goal_6.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_7 : get_row_entail_wit_7_split_goal_7.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_8 : get_row_entail_wit_7_split_goal_8.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_9 : get_row_entail_wit_7_split_goal_9.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7_split_goal_spatial : get_row_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof. Admitted. 

Lemma proof_of_get_row_partial_solve_wit_3_pure_split_goal_1 : get_row_partial_solve_wit_3_pure_split_goal_1.
Proof. pre_process. lia. Qed.

Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof. pre_process. Qed.
