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
From SimpleC.EE.CAV.verify_20260713_00471724165_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260713_00471724165_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Lemma proof_of_minPath_safety_wit_8_split_goal_1 : minPath_safety_wit_8_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_minPath_safety_wit_8_split_goal_2 : minPath_safety_wit_8_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_minPath_safety_wit_8 : minPath_safety_wit_8.
Proof.
  left; pre_process.
Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_1 : minPath_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
  repeat split; try lia.
  right.
  intros r c Hscan.
  assert (False) as Hfalse.
  {
    destruct Hscan as [[Hr0 Hr1] [[Hc0 Hc1] Hord]].
    destruct Hord as [Hr | [Hr Hc]]; lia.
  }
  contradiction.
Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_2 : minPath_entail_wit_1_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_minPath_entail_wit_1_split_goal_spatial : minPath_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  left.
  pre_process.
  Exists retval_2.
  entailer!.
  unfold find_one_scan_state_129, no_one_before_129, scanned_before_129.
  repeat split; try lia.
  right.
  intros r c Hscan.
  assert (False) as Hfalse.
  {
    destruct Hscan as [[Hr0 Hr1] [[Hc0 Hc1] Hord]].
    destruct Hord as [Hr | [Hr Hc]]; lia.
  }
  contradiction.
Qed.

Lemma proof_of_minPath_entail_wit_3_split_goal_1 : minPath_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  eapply PreH14; lia.
Qed.

Lemma proof_of_minPath_entail_wit_3_split_goal_2 : minPath_entail_wit_3_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_minPath_entail_wit_3_split_goal_spatial : minPath_entail_wit_3_split_goal_spatial.
Proof.
  pre_process.
  rewrite (PreH14 i) by lia.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i row_ptr_2 j n_pre (Znth i rows __default__List_Z) 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i row_ptr_2 j 0 n_pre (Znth i rows __default__List_Z)).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    cancel.
Qed.

Lemma proof_of_minPath_entail_wit_3 : minPath_entail_wit_3.
Proof.
  left.
  pre_process.
  prop_apply (IntPtrArray2.full_Zlength grid_pre n_pre rows).
  Intros.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i grid_pre i n_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite (Znth_indep rows i nil __default__List_Z) by lia.
    change
      (IntPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z))
      with
      (IntArray.full row_ptr
        (Zlength (Znth i rows __default__List_Z))
        (Znth i rows __default__List_Z)).
    rewrite (PreH14 i) by lia.
    sep_apply_l_atomic (IntArray.full_split_to_missing_i row_ptr j n_pre (Znth i rows __default__List_Z) 0).
    + dump_pre_spatial. lia.
    + Intros_r cell.
      Exists cell, out_data_2.
      apply_sepcon_adjoint.
      Intros_p Hcell.
      subst cell.
      rewrite sizeof_ptr.
      cancel.
Qed.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_1 : minPath_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_2 : minPath_entail_wit_4_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_1_split_goal_spatial : minPath_entail_wit_4_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_4_2_split_goal_1 : minPath_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_2 : minPath_entail_wit_4_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_2_split_goal_spatial : minPath_entail_wit_4_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_6_split_goal_1 : minPath_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_6_split_goal_2 : minPath_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_6_split_goal_spatial : minPath_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_8_split_goal_1 : minPath_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_2 : minPath_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8_split_goal_spatial : minPath_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_9_split_goal_1 : minPath_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_split_goal_2 : minPath_entail_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9_split_goal_spatial : minPath_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_9 : minPath_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_10 : minPath_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_1_split_goal_1 : minPath_entail_wit_11_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1_split_goal_2 : minPath_entail_wit_11_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1_split_goal_spatial : minPath_entail_wit_11_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_2_split_goal_1 : minPath_entail_wit_11_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2_split_goal_2 : minPath_entail_wit_11_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2_split_goal_spatial : minPath_entail_wit_11_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_11_3_split_goal_1 : minPath_entail_wit_11_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3_split_goal_2 : minPath_entail_wit_11_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3_split_goal_spatial : minPath_entail_wit_11_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_1_split_goal_1 : minPath_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1_split_goal_2 : minPath_entail_wit_13_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1_split_goal_spatial : minPath_entail_wit_13_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_2_split_goal_1 : minPath_entail_wit_13_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2_split_goal_2 : minPath_entail_wit_13_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2_split_goal_spatial : minPath_entail_wit_13_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_13_3_split_goal_1 : minPath_entail_wit_13_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3_split_goal_2 : minPath_entail_wit_13_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3_split_goal_spatial : minPath_entail_wit_13_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_14 : minPath_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_1_split_goal_1 : minPath_entail_wit_15_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1_split_goal_2 : minPath_entail_wit_15_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1_split_goal_spatial : minPath_entail_wit_15_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_2_split_goal_1 : minPath_entail_wit_15_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2_split_goal_2 : minPath_entail_wit_15_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2_split_goal_spatial : minPath_entail_wit_15_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_15_3_split_goal_1 : minPath_entail_wit_15_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3_split_goal_2 : minPath_entail_wit_15_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3_split_goal_spatial : minPath_entail_wit_15_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_16 : minPath_entail_wit_16.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_1_split_goal_1 : minPath_entail_wit_17_1_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_1_split_goal_2 : minPath_entail_wit_17_1_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_1_split_goal_spatial : minPath_entail_wit_17_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_2_split_goal_1 : minPath_entail_wit_17_2_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_2_split_goal_2 : minPath_entail_wit_17_2_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_2_split_goal_spatial : minPath_entail_wit_17_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_17_3_split_goal_1 : minPath_entail_wit_17_3_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_3_split_goal_2 : minPath_entail_wit_17_3_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_3_split_goal_spatial : minPath_entail_wit_17_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_17_3 : minPath_entail_wit_17_3.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_18_split_goal_1 : minPath_entail_wit_18_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_18_split_goal_2 : minPath_entail_wit_18_split_goal_2.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_19_split_goal_1 : minPath_entail_wit_19_split_goal_1.
Proof. Abort.

Lemma proof_of_minPath_entail_wit_19 : minPath_entail_wit_19.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_20_1 : minPath_entail_wit_20_1.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_20_2 : minPath_entail_wit_20_2.
Proof. Admitted. 

Lemma proof_of_minPath_entail_wit_21 : minPath_entail_wit_21.
Proof. Admitted. 

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof. Admitted. 
