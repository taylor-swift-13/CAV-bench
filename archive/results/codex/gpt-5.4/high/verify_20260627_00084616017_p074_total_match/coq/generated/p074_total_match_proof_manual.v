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
From SimpleC.EE.CAV.verify_20260627_00084616017_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260627_00084616017_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260627_00084616017_p074_total_match.deps.p074_total_match.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + len)).
  {
    destruct PreH8 as [Hrows1_len _].
    eapply total_prefix_state_74_step; eauto.
    rewrite Hrows1_len. lia.
  }
  pose proof (total_prefix_state_74_bound rows1 (i + 1) (num1 + len) Hstep) as Hbound.
  destruct PreH8 as [_ [_ [Htot _]]].
  lia.
Qed.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + len)).
  {
    destruct PreH8 as [Hrows1_len _].
    eapply total_prefix_state_74_step; eauto.
    rewrite Hrows1_len. lia.
  }
  pose proof (total_prefix_state_74_nonneg rows1 (i + 1) (num1 + len) Hstep) as Hnonneg.
  lia.
Qed.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left.
  pre_process_default.
  entailer!.
  - assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + len)).
    {
      destruct PreH8 as [Hrows1_len _].
      eapply total_prefix_state_74_step; eauto.
      rewrite Hrows1_len. lia.
    }
    pose proof (total_prefix_state_74_nonneg rows1 (i + 1) (num1 + len) Hstep) as Hnonneg.
    lia.
  - assert (Hstep : total_prefix_state_74 rows1 (i + 1) (num1 + len)).
    {
      destruct PreH8 as [Hrows1_len _].
      eapply total_prefix_state_74_step; eauto.
      rewrite Hrows1_len. lia.
    }
    pose proof (total_prefix_state_74_bound rows1 (i + 1) (num1 + len) Hstep) as Hbound.
    destruct PreH8 as [_ [_ [Htot _]]].
    lia.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + len)).
  {
    destruct PreH9 as [Hrows2_len _].
    eapply total_prefix_state_74_step; eauto.
    rewrite Hrows2_len. lia.
  }
  pose proof (total_prefix_state_74_bound rows2 (i + 1) (num2 + len) Hstep) as Hbound.
  destruct PreH9 as [_ [_ [Htot _]]].
  lia.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + len)).
  {
    destruct PreH9 as [Hrows2_len _].
    eapply total_prefix_state_74_step; eauto.
    rewrite Hrows2_len. lia.
  }
  pose proof (total_prefix_state_74_nonneg rows2 (i + 1) (num2 + len) Hstep) as Hnonneg.
  lia.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left.
  pre_process_default.
  entailer!.
  - assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + len)).
    {
      destruct PreH9 as [Hrows2_len _].
      eapply total_prefix_state_74_step; eauto.
      rewrite Hrows2_len. lia.
    }
    pose proof (total_prefix_state_74_nonneg rows2 (i + 1) (num2 + len) Hstep) as Hnonneg.
    lia.
  - assert (Hstep : total_prefix_state_74 rows2 (i + 1) (num2 + len)).
    {
      destruct PreH9 as [Hrows2_len _].
      eapply total_prefix_state_74_step; eauto.
      rewrite Hrows2_len. lia.
    }
    pose proof (total_prefix_state_74_bound rows2 (i + 1) (num2 + len) Hstep) as Hbound.
    destruct PreH9 as [_ [_ [Htot _]]].
    lia.
Qed.

Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  apply total_prefix_state_74_initial.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  apply total_prefix_state_74_initial.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_1 : total_match_entail_wit_2_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows1 lst1_size i PreH9 ltac:(lia)) as Hrow.
  destruct Hrow as [Hshape _].
  exact Hshape.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_2 : total_match_entail_wit_2_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows1 lst1_size i PreH9 ltac:(lia)) as Hrow.
  destruct Hrow as [_ [_ [Hlt _]]].
  exact Hlt.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_3 : total_match_entail_wit_2_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows1 lst1_size i PreH9 ltac:(lia)) as Hrow.
  destruct Hrow as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_spatial : total_match_entail_wit_2_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof (rows_well_formed_74_row rows1 lst1_size i PreH9 ltac:(lia)) as Hrow.
  destruct Hrow as [Hshape [_ [_ Hlen]]].
  subst.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_4_split_goal_1 : total_match_entail_wit_4_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  exact PreH10.
Qed.

Lemma proof_of_total_match_entail_wit_4_split_goal_2 : total_match_entail_wit_4_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  exact PreH10.
Qed.

Lemma proof_of_total_match_entail_wit_4_split_goal_3 : total_match_entail_wit_4_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows1 lst1_size i PreH10 ltac:(lia)) as Hrow.
  exact PreH10.
Qed.

Lemma proof_of_total_match_entail_wit_4_split_goal_4 : total_match_entail_wit_4_split_goal_4.
Proof.
  pre_process_default.
  entailer!.
  subst retval.
  pose proof (row_len_z_74_nonneg (Znth i rows1 nil)).
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_spatial : total_match_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_7_split_goal_1 : total_match_entail_wit_7_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  destruct PreH8 as [Hrows1_len _].
  rewrite Hrows1_len in PreH3.
  assert (i = lst1_size) by lia.
  subst i.
  exact PreH7.
Qed.

Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_8_split_goal_1 : total_match_entail_wit_8_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  subst num2.
  apply total_prefix_state_74_initial.
Qed.

Lemma proof_of_total_match_entail_wit_8_split_goal_2 : total_match_entail_wit_8_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  destruct PreH6 as [_ [Hsz _]].
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_9_split_goal_1 : total_match_entail_wit_9_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows2 lst2_size i PreH10 ltac:(lia)) as Hrow.
  destruct Hrow as [Hshape _].
  exact Hshape.
Qed.

Lemma proof_of_total_match_entail_wit_9_split_goal_2 : total_match_entail_wit_9_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows2 lst2_size i PreH10 ltac:(lia)) as Hrow.
  destruct Hrow as [_ [_ [Hlt _]]].
  exact Hlt.
Qed.

Lemma proof_of_total_match_entail_wit_9_split_goal_3 : total_match_entail_wit_9_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  pose proof (rows_well_formed_74_row rows2 lst2_size i PreH10 ltac:(lia)) as Hrow.
  destruct Hrow as [_ [Hvalid _]].
  exact Hvalid.
Qed.

Lemma proof_of_total_match_entail_wit_9_split_goal_spatial : total_match_entail_wit_9_split_goal_spatial.
Proof.
  pre_process_default.
  pose proof (rows_well_formed_74_row rows2 lst2_size i PreH10 ltac:(lia)) as Hrow.
  destruct Hrow as [Hshape [_ [_ Hlen]]].
  subst.
  entailer!.
Qed.

Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_11_split_goal_1 : total_match_entail_wit_11_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  exact PreH10.
Qed.

Lemma proof_of_total_match_entail_wit_11_split_goal_2 : total_match_entail_wit_11_split_goal_2.
Proof.
  pre_process_default.
  entailer!.
  exact PreH10.
Qed.

Lemma proof_of_total_match_entail_wit_11_split_goal_3 : total_match_entail_wit_11_split_goal_3.
Proof.
  pre_process_default.
  entailer!.
  exact PreH6.
Qed.

Lemma proof_of_total_match_entail_wit_11_split_goal_4 : total_match_entail_wit_11_split_goal_4.
Proof.
  pre_process_default.
  entailer!.
  subst retval.
  pose proof (row_len_z_74_nonneg (Znth i rows2 nil)).
  lia.
Qed.

Lemma proof_of_total_match_entail_wit_11 : total_match_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_12_split_goal_1 : total_match_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_12_split_goal_spatial : total_match_entail_wit_12_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_12 : total_match_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_14_split_goal_1 : total_match_entail_wit_14_split_goal_1.
Proof.
  pre_process_default.
  entailer!.
  destruct PreH9 as [Hrows2_len _].
  rewrite Hrows2_len in PreH3.
  assert (i = lst2_size) by lia.
  subst i.
  exact PreH5.
Qed.

Lemma proof_of_total_match_entail_wit_14 : total_match_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof. Admitted. 

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof. Admitted. 
