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
From SimpleC.EE.CAV.verify_20260707_19031924093_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260707_19031924093_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

Lemma proof_of_get_row_safety_wit_3_split_goal_1 : get_row_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3_split_goal_2 : get_row_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  pre_process.
  assert (0 <= total_cells_prefix_87 matrix i <= 10000).
  { admit. }
  assert (0 <= Znth i sizes 0 <= 100) by (apply PreH11; lia).
  split_pures; dump_pre_spatial; lia.
Admitted.

Lemma proof_of_get_row_safety_wit_6_split_goal_1 : get_row_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_6_split_goal_2 : get_row_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof. Admitted. 

Lemma proof_of_get_row_safety_wit_7_split_goal_1 : get_row_safety_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_7_split_goal_2 : get_row_safety_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof. Admitted. 

Lemma proof_of_get_row_safety_wit_13_split_goal_1 : get_row_safety_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_13_split_goal_2 : get_row_safety_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Proof. Admitted. 

Lemma proof_of_get_row_safety_wit_16_split_goal_1 : get_row_safety_wit_16_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_16_split_goal_2 : get_row_safety_wit_16_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Proof. Admitted. 

Lemma proof_of_get_row_safety_wit_18_split_goal_1 : get_row_safety_wit_18_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_18_split_goal_2 : get_row_safety_wit_18_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_1_split_goal_1 : get_row_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_1_split_goal_2 : get_row_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_2_split_goal_1 : get_row_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_3_split_goal_1 : get_row_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3_split_goal_2 : get_row_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_4_split_goal_1 : get_row_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_2 : get_row_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_3 : get_row_entail_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_4 : get_row_entail_wit_4_split_goal_4.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_5 : get_row_entail_wit_4_split_goal_5.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_spatial : get_row_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_5_1 : get_row_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_5_2_split_goal_1 : get_row_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_5_2 : get_row_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_get_row_entail_wit_6_split_goal_spatial : get_row_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6 : get_row_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof. Admitted. 

Lemma proof_of_get_row_partial_solve_wit_3_pure_split_goal_1 : get_row_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_partial_solve_wit_3_pure_split_goal_2 : get_row_partial_solve_wit_3_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof. Admitted. 

