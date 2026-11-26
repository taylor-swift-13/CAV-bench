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
From SimpleC.EE.CAV.verify_20260705_20572918331_p112_reverse_delete Require Import p112_reverse_delete_goal.
From SimpleC.EE.CAV.verify_20260705_20572918331_p112_reverse_delete Require Import p112_reverse_delete_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import coins_112.
Local Open Scope sac.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_1 : reverse_delete_safety_wit_20_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_20_split_goal_2 : reverse_delete_safety_wit_20_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_20 : reverse_delete_safety_wit_20.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_1 : reverse_delete_safety_wit_21_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_21_split_goal_2 : reverse_delete_safety_wit_21_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_21 : reverse_delete_safety_wit_21.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_1 : reverse_delete_safety_wit_22_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_22_split_goal_2 : reverse_delete_safety_wit_22_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_22 : reverse_delete_safety_wit_22.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_1 : reverse_delete_safety_wit_23_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_23_split_goal_2 : reverse_delete_safety_wit_23_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_23 : reverse_delete_safety_wit_23.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_1 : reverse_delete_safety_wit_28_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_28_split_goal_2 : reverse_delete_safety_wit_28_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_28 : reverse_delete_safety_wit_28.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_1 : reverse_delete_safety_wit_29_split_goal_1.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_29_split_goal_2 : reverse_delete_safety_wit_29_split_goal_2.
Proof. pre_process. entailer!. lia. Qed.

Lemma proof_of_reverse_delete_safety_wit_29 : reverse_delete_safety_wit_29.
Proof. left. pre_process. entailer!. split; lia. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_1 : reverse_delete_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold filter_prefix_state_112, delete_chars_z.
  reflexivity.
Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_2 : reverse_delete_entail_wit_1_split_goal_2.
Proof. pre_process. reflexivity. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_3 : reverse_delete_entail_wit_1_split_goal_3.
Proof. pre_process. lia. Qed.

Lemma proof_of_reverse_delete_entail_wit_1_split_goal_spatial : reverse_delete_entail_wit_1_split_goal_spatial.
Proof. pre_process. cancel. Qed.

Lemma proof_of_reverse_delete_entail_wit_1 : reverse_delete_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists (@nil Z).
  entailer!.
  unfold filter_prefix_state_112, delete_chars_z.
  simpl.
  auto.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_1 : reverse_delete_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold filter_prefix_state_112 in *.
  subst filtered_l_2.
  simpl.
  destruct PreH2 as [[? ?] | [? ?]]; try lia.
  simpl in H0. rewrite H0. reflexivity.
Qed.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_2 : reverse_delete_entail_wit_2_split_goal_2.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_3 : reverse_delete_entail_wit_2_split_goal_3.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_4 : reverse_delete_entail_wit_2_split_goal_4.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_2_split_goal_spatial : reverse_delete_entail_wit_2_split_goal_spatial.
Proof. Admitted.

Lemma proof_of_reverse_delete_entail_wit_2 : reverse_delete_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_1 : reverse_delete_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_2 : reverse_delete_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_3 : reverse_delete_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3_split_goal_spatial : reverse_delete_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_entail_wit_3 : reverse_delete_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_5 : reverse_delete_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_6 : reverse_delete_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_7_1 : reverse_delete_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_7_2 : reverse_delete_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_8_1 : reverse_delete_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_8_2 : reverse_delete_entail_wit_8_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_8_3 : reverse_delete_entail_wit_8_3.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_8_4 : reverse_delete_entail_wit_8_4.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_13_1 : reverse_delete_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_reverse_delete_entail_wit_13_2 : reverse_delete_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_return_wit_1_split_goal_1 : reverse_delete_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_1_split_goal_spatial : reverse_delete_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_1 : reverse_delete_return_wit_1.
Proof. Admitted. 

Lemma proof_of_reverse_delete_return_wit_2_split_goal_1 : reverse_delete_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_2_split_goal_spatial : reverse_delete_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_reverse_delete_return_wit_2 : reverse_delete_return_wit_2.
Proof. Admitted. 

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure_split_goal_1 : reverse_delete_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_2_pure : reverse_delete_partial_solve_wit_2_pure.
Proof. Admitted. 

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_1 : reverse_delete_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure_split_goal_2 : reverse_delete_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_reverse_delete_partial_solve_wit_5_pure : reverse_delete_partial_solve_wit_5_pure.
Proof. Admitted. 
