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
From SimpleC.EE.CAV.proof_20260630_01355715598_p158_find_max Require Import p158_find_max_goal.
From SimpleC.EE.CAV.proof_20260630_01355715598_p158_find_max Require Import p158_find_max_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_entail_wit_1_split_goal_1 : find_max_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("seen")) 128).
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_2_split_goal_1 : find_max_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold zeros.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite repeat_app.
  reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - assert (Hzeros : (zeros k +:: 0) = zeros (k + 1)).
    {
      unfold zeros.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite repeat_app.
      reflexivity.
    }
    rewrite Hzeros.
    cancel.
  - entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  left.
  pre_process.
  assert (Hk : k = 128) by lia.
  subst k.
  Exists (zeros 128).
  split_pure_spatial.
  - change (IntArray.full (&("seen")) 128 (zeros 128))
      with (IntArray.seg (&("seen")) 0 128 (zeros 128)).
    rewrite IntArray.undef_seg_empty.
    entailer!.
  - entailer!.
    subst.
    unfold best_prefix_state_158.
    unfold rows_well_formed_158 in PreH12.
    destruct PreH12 as [Hrows _].
    split.
    + rewrite Hrows. lia.
    + left. lia.
Qed.

Lemma proof_of_find_max_entail_wit_4_split_goal_spatial : find_max_entail_wit_4_split_goal_spatial.
Proof.
  pre_process.
  rewrite (Znth_indep rows i nil __default__List_Z) by lia.
  cancel.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  left.
  pre_process.
  prop_apply (CharPtrArray2.full_Zlength words_pre words_size_pre rows).
  Intros_p Hrows.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i words_pre i words_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr, seen_l_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    split_pure_spatial.
    + cancel.
    + split_pures; try lia; auto.
Qed.

Lemma proof_of_find_max_entail_wit_5_split_goal_1 : find_max_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold reset_prefix_state_158.
  split; [lia|].
  split; [assumption|].
  intros c Hc.
  lia.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  left.
  pre_process.
  Exists row_ptr_2, seen_l_2.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold reset_prefix_state_158.
    split; [lia|].
    split; [assumption|].
    intros c Hc.
    lia.
Qed.

Lemma proof_of_find_max_entail_wit_6_split_goal_1 : find_max_entail_wit_6_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold reset_prefix_state_158 in *.
  destruct PreH19 as [Hk [Hlen Hzero]].
  split; [lia|].
  split; [assumption|].
  intros c Hc.
  destruct (Z.eq_dec c k).
  - subst c.
    rewrite replace_Znth_same by lia.
    reflexivity.
  - rewrite replace_Znth_diff by lia.
    apply Hzero.
    lia.
Qed.

Lemma proof_of_find_max_entail_wit_6_split_goal_2 : find_max_entail_wit_6_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  left.
  pre_process.
  Exists row_ptr_2, (replace_Znth k 0 seen_l_2).
  split_pure_spatial.
  - cancel.
  - entailer!.
    + unfold reset_prefix_state_158 in *.
      destruct PreH19 as [Hk [Hlen Hzero]].
      split; [lia|].
      split; [rewrite Zlength_replace_Znth; assumption|].
      intros c Hc.
      destruct (Z.eq_dec c k).
      * subst c.
        rewrite replace_Znth_same by lia.
        reflexivity.
      * rewrite replace_Znth_diff by lia.
        apply Hzero.
        lia.
    + rewrite Zlength_replace_Znth.
      assumption.
Qed.

Lemma proof_of_find_max_entail_wit_7_split_goal_1 : find_max_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_8_split_goal_1 : find_max_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_2 : find_max_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_3 : find_max_entail_wit_8_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_spatial : find_max_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_9_split_goal_1 : find_max_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_2 : find_max_entail_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_3 : find_max_entail_wit_9_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_4 : find_max_entail_wit_9_split_goal_4.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_spatial : find_max_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_10_split_goal_1 : find_max_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10_split_goal_2 : find_max_entail_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10_split_goal_3 : find_max_entail_wit_10_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10 : find_max_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_11_1_split_goal_1 : find_max_entail_wit_11_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_1_split_goal_2 : find_max_entail_wit_11_1_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_1_split_goal_3 : find_max_entail_wit_11_1_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_1 : find_max_entail_wit_11_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_11_2_split_goal_1 : find_max_entail_wit_11_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_11_2 : find_max_entail_wit_11_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_15_1_split_goal_1 : find_max_entail_wit_15_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_1_split_goal_spatial : find_max_entail_wit_15_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_1 : find_max_entail_wit_15_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_15_2_split_goal_1 : find_max_entail_wit_15_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_2_split_goal_spatial : find_max_entail_wit_15_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_2 : find_max_entail_wit_15_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_15_3_split_goal_1 : find_max_entail_wit_15_3_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_3_split_goal_spatial : find_max_entail_wit_15_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_3 : find_max_entail_wit_15_3.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_15_4_split_goal_1 : find_max_entail_wit_15_4_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_4_split_goal_spatial : find_max_entail_wit_15_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_4 : find_max_entail_wit_15_4.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_15_5_split_goal_1 : find_max_entail_wit_15_5_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_5_split_goal_spatial : find_max_entail_wit_15_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_15_5 : find_max_entail_wit_15_5.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_17_split_goal_1 : find_max_entail_wit_17_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17_split_goal_2 : find_max_entail_wit_17_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17_split_goal_spatial : find_max_entail_wit_17_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_17 : find_max_entail_wit_17.
Proof. Admitted. 
