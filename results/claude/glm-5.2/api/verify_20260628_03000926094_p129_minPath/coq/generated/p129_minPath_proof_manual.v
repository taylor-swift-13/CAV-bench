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
From SimpleC.EE.CAV.verify_20260628_03000926094_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260628_03000926094_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.


Lemma proof_of_minPath_safety_wit_9_split_goal_1 : minPath_safety_wit_9_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_safety_wit_9_split_goal_2 : minPath_safety_wit_9_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_1_split_goal_1 : minPath_entail_wit_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_1_split_goal_2 : minPath_entail_wit_1_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_1_split_goal_spatial : minPath_entail_wit_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 k_pre).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre).
    cancel (IntPtrArray2.full grid_pre n_pre rows).
  - split_pures; try (dump_pre_spatial; assumption).
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129. repeat split; try lia. right. intros r c H. destruct H as [H1 H2]. destruct H1. destruct H2. lia.
Qed.


Lemma proof_of_minPath_entail_wit_3_split_goal_1 : minPath_entail_wit_3_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_3_split_goal_2 : minPath_entail_wit_3_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_3_split_goal_spatial : minPath_entail_wit_3_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_5_1_split_goal_1 : minPath_entail_wit_5_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_5_1_split_goal_spatial : minPath_entail_wit_5_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_5_1 : minPath_entail_wit_5_1.
Proof.
  pre_process. Exists row_ptr_2. split_pure_spatial.
  - cancel (IntArray.full row_ptr_2 n_pre (Znth i rows nil)).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre).
    cancel (IntArray.undef_full data k_pre).
    cancel (IntPtrArray2.missing_i grid_pre n_pre i row_ptr_2 rows).
    cancel (((grid_pre + (i * sizeof(PTR) )) # Ptr |-> row_ptr_2)).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial. unfold find_one_scan_state_129, one_pos_z_129, no_one_before_129, scanned_before_129. repeat split; try lia; try assumption.
Qed.


Lemma proof_of_minPath_entail_wit_5_2_split_goal_1 : minPath_entail_wit_5_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_5_2_split_goal_spatial : minPath_entail_wit_5_2_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_5_2 : minPath_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_6_split_goal_1 : minPath_entail_wit_6_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_6_split_goal_2 : minPath_entail_wit_6_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_6_split_goal_spatial : minPath_entail_wit_6_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_7_split_goal_1 : minPath_entail_wit_7_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_7_split_goal_2 : minPath_entail_wit_7_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_7_split_goal_spatial : minPath_entail_wit_7_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_8_split_goal_1 : minPath_entail_wit_8_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_8_split_goal_2 : minPath_entail_wit_8_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_8_split_goal_spatial : minPath_entail_wit_8_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_9_split_goal_1 : minPath_entail_wit_9_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_9_split_goal_2 : minPath_entail_wit_9_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_9_split_goal_spatial : minPath_entail_wit_9_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.undef_full data k_pre).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> k_pre).
    cancel (IntPtrArray2.full grid_pre n_pre rows).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    + dump_pre_spatial. unfold checked_neighbor_min_129. repeat split; try lia; try assumption.
Qed.


Lemma proof_of_minPath_entail_wit_10_split_goal_1 : minPath_entail_wit_10_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_10_split_goal_2 : minPath_entail_wit_10_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_10_split_goal_spatial : minPath_entail_wit_10_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_10 : minPath_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_1_split_goal_1 : minPath_entail_wit_11_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_1_split_goal_2 : minPath_entail_wit_11_1_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_1_split_goal_spatial : minPath_entail_wit_11_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_2_split_goal_1 : minPath_entail_wit_11_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_2_split_goal_2 : minPath_entail_wit_11_2_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_2_split_goal_spatial : minPath_entail_wit_11_2_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_3_split_goal_1 : minPath_entail_wit_11_3_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_3_split_goal_2 : minPath_entail_wit_11_3_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_3_split_goal_spatial : minPath_entail_wit_11_3_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_12_split_goal_1 : minPath_entail_wit_12_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_12_split_goal_2 : minPath_entail_wit_12_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_12_split_goal_spatial : minPath_entail_wit_12_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_1_split_goal_1 : minPath_entail_wit_13_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_1_split_goal_2 : minPath_entail_wit_13_1_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_1_split_goal_spatial : minPath_entail_wit_13_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_2_split_goal_1 : minPath_entail_wit_13_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_2_split_goal_2 : minPath_entail_wit_13_2_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_2_split_goal_spatial : minPath_entail_wit_13_2_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_3_split_goal_1 : minPath_entail_wit_13_3_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_3_split_goal_2 : minPath_entail_wit_13_3_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_3_split_goal_spatial : minPath_entail_wit_13_3_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_14_split_goal_1 : minPath_entail_wit_14_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_14_split_goal_2 : minPath_entail_wit_14_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_14_split_goal_spatial : minPath_entail_wit_14_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_14 : minPath_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_1_split_goal_1 : minPath_entail_wit_15_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_1_split_goal_2 : minPath_entail_wit_15_1_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_1_split_goal_spatial : minPath_entail_wit_15_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_2_split_goal_1 : minPath_entail_wit_15_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_2_split_goal_2 : minPath_entail_wit_15_2_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_2_split_goal_spatial : minPath_entail_wit_15_2_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_3_split_goal_1 : minPath_entail_wit_15_3_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_3_split_goal_2 : minPath_entail_wit_15_3_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_3_split_goal_spatial : minPath_entail_wit_15_3_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_16_split_goal_1 : minPath_entail_wit_16_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_16_split_goal_2 : minPath_entail_wit_16_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_16_split_goal_spatial : minPath_entail_wit_16_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_16 : minPath_entail_wit_16.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_1 : minPath_entail_wit_17_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_2 : minPath_entail_wit_17_1_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_3 : minPath_entail_wit_17_1_split_goal_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_4 : minPath_entail_wit_17_1_split_goal_4.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_spatial : minPath_entail_wit_17_1_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_1 : minPath_entail_wit_17_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_2 : minPath_entail_wit_17_2_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_3 : minPath_entail_wit_17_2_split_goal_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_4 : minPath_entail_wit_17_2_split_goal_4.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_spatial : minPath_entail_wit_17_2_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_1 : minPath_entail_wit_17_3_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_2 : minPath_entail_wit_17_3_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_3 : minPath_entail_wit_17_3_split_goal_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_4 : minPath_entail_wit_17_3_split_goal_4.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_spatial : minPath_entail_wit_17_3_split_goal_spatial.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3 : minPath_entail_wit_17_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_18_split_goal_1 : minPath_entail_wit_18_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_18_split_goal_2 : minPath_entail_wit_18_split_goal_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_19_1_split_goal_1 : minPath_entail_wit_19_1_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_19_1 : minPath_entail_wit_19_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_19_2_split_goal_1 : minPath_entail_wit_19_2_split_goal_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_19_2 : minPath_entail_wit_19_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_20 : minPath_entail_wit_20.
Proof. Admitted. 

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof. Admitted. 

