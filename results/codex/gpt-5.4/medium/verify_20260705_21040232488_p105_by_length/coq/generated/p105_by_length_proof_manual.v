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
From SimpleC.EE.CAV.verify_20260705_21040232488_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.verify_20260705_21040232488_p105_by_length Require Import p105_by_length_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p105_by_length.
Local Open Scope sac.

Lemma proof_of_by_length_entail_wit_1_split_goal_1 : by_length_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  apply digit_payloads_string_safe_105_proof.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_2 : by_length_entail_wit_1_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Nine"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_3 : by_length_entail_wit_1_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Eight"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_4 : by_length_entail_wit_1_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Seven"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_5 : by_length_entail_wit_1_split_goal_5.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Six"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_6 : by_length_entail_wit_1_split_goal_6.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Five"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_7 : by_length_entail_wit_1_split_goal_7.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Four"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_8 : by_length_entail_wit_1_split_goal_8.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Three"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_9 : by_length_entail_wit_1_split_goal_9.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "Two"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_10 : by_length_entail_wit_1_split_goal_10.
Proof.
  pre_process.
  entailer!.
  unfold digit_ptr_105, digit_literal_105.
  vm_compute.
  destruct (LitMap "One"%string).
  all: reflexivity.
Qed.

Lemma proof_of_by_length_entail_wit_1_split_goal_spatial : by_length_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_2_split_goal_1 : by_length_entail_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_2 : by_length_entail_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_spatial : by_length_entail_wit_2_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite (IntArray.seg_empty retval_3 0 0).
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_3_split_goal_1 : by_length_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_2 : by_length_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_spatial : by_length_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_4_split_goal_spatial : by_length_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_5_split_goal_1 : by_length_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_2 : by_length_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_3 : by_length_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_spatial : by_length_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_6 : by_length_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_7 : by_length_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_8 : by_length_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_1 : by_length_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_2 : by_length_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_3 : by_length_entail_wit_9_3.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_4 : by_length_entail_wit_9_4.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_5 : by_length_entail_wit_9_5.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_6 : by_length_entail_wit_9_6.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_7 : by_length_entail_wit_9_7.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_8 : by_length_entail_wit_9_8.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_9 : by_length_entail_wit_9_9.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_10 : by_length_entail_wit_9_10.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_9_11 : by_length_entail_wit_9_11.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_10 : by_length_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_by_length_entail_wit_11 : by_length_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_by_length_return_wit_1 : by_length_return_wit_1.
Proof. Admitted. 
