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
From SimpleC.EE.CAV.verify_20260713_05173624168_p158_find_max Require Import p158_find_max_goal.
From SimpleC.EE.CAV.verify_20260713_05173624168_p158_find_max Require Import p158_find_max_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.
Local Open Scope sac.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_2_split_goal_1 : find_max_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH17 as [Hk [Hlen Hzero]].
  entailer!.
  - rewrite Zlength_replace_Znth, Hlen. reflexivity.
  - intros c Hc.
    destruct (Z.eq_dec c k) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hzero.
      lia.
Qed.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  unfold find_max_entail_wit_2.
  right.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH17 as [Hk [Hlen Hzero]].
  entailer!.
  - rewrite Zlength_replace_Znth, Hlen. reflexivity.
  - intros c Hc.
    destruct (Z.eq_dec c k) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hzero.
      lia.
Qed.

Lemma proof_of_find_max_entail_wit_3_split_goal_1 : find_max_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  unfold reset_prefix_state_158 in *.
  entailer!.
  assert (k = 128) by lia.
  subst k.
  destruct PreH17 as [_ [_ Hzero]].
  exact Hzero.
Qed.

Lemma proof_of_find_max_entail_wit_3_split_goal_2 : find_max_entail_wit_3_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold best_prefix_state_158.
  split.
  - pose proof Zlength_nonneg rows. lia.
  - left. repeat split; lia.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  unfold find_max_entail_wit_3.
  right.
  pre_process.
  entailer!.
  - unfold best_prefix_state_158.
    split.
    + pose proof Zlength_nonneg rows. lia.
    + left. repeat split; lia.
  - unfold reset_prefix_state_158 in *.
    assert (k = 128) by lia.
    subst k.
    exact PreH17.
Qed.

Lemma proof_of_find_max_entail_wit_4_split_goal_1 : find_max_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH14 as [_ [Hlen _]].
  entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  unfold find_max_entail_wit_4.
  right.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH14 as [_ [Hlen _]].
  entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_5_split_goal_1 : find_max_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH15 as [Hk [Hlen Hzero]].
  entailer!.
  - rewrite Zlength_replace_Znth, Hlen. reflexivity.
  - intros c Hc.
    destruct (Z.eq_dec c k) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hzero.
      lia.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  unfold find_max_entail_wit_5.
  right.
  pre_process.
  unfold reset_prefix_state_158 in *.
  destruct PreH15 as [Hk [Hlen Hzero]].
  entailer!.
  - rewrite Zlength_replace_Znth, Hlen. reflexivity.
  - intros c Hc.
    destruct (Z.eq_dec c k) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hzero.
      lia.
Qed.

Lemma proof_of_find_max_entail_wit_6_split_goal_1 : find_max_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6_split_goal_spatial : find_max_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_7_split_goal_spatial : find_max_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_8_split_goal_1 : find_max_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8_split_goal_2 : find_max_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_9_split_goal_1 : find_max_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_2 : find_max_entail_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9_split_goal_3 : find_max_entail_wit_9_split_goal_3.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_10_1_split_goal_1 : find_max_entail_wit_10_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10_1_split_goal_2 : find_max_entail_wit_10_1_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_10_2_split_goal_1 : find_max_entail_wit_10_2_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_1_split_goal_1 : find_max_entail_wit_13_1_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_1_split_goal_2 : find_max_entail_wit_13_1_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_1_split_goal_spatial : find_max_entail_wit_13_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_1 : find_max_entail_wit_13_1.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_2 : find_max_entail_wit_13_2.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_3 : find_max_entail_wit_13_3.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_4_split_goal_1 : find_max_entail_wit_13_4_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_4_split_goal_2 : find_max_entail_wit_13_4_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_4_split_goal_spatial : find_max_entail_wit_13_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_4 : find_max_entail_wit_13_4.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_13_5_split_goal_1 : find_max_entail_wit_13_5_split_goal_1.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_5_split_goal_2 : find_max_entail_wit_13_5_split_goal_2.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_5_split_goal_spatial : find_max_entail_wit_13_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_find_max_entail_wit_13_5 : find_max_entail_wit_13_5.
Proof. Admitted. 

Lemma proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Proof. Admitted. 

Lemma proof_of_find_max_partial_solve_wit_4_pure_split_goal_1 : find_max_partial_solve_wit_4_pure_split_goal_1.
Proof.
  pre_process.
  pose proof PreH22 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [Hvalid _]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_4_pure_split_goal_2 : find_max_partial_solve_wit_4_pure_split_goal_2.
Proof.
  pre_process.
  pose proof PreH22 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [_ [Hlen _]]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_4_pure : find_max_partial_solve_wit_4_pure.
Proof.
  unfold find_max_partial_solve_wit_4_pure.
  right.
  pre_process.
  pose proof PreH22 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [Hvalid [Hlen _]]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure_split_goal_1 : find_max_partial_solve_wit_7_pure_split_goal_1.
Proof.
  pre_process.
  pose proof PreH21 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [Hvalid _]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure_split_goal_2 : find_max_partial_solve_wit_7_pure_split_goal_2.
Proof.
  pre_process.
  pose proof PreH21 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf best_idx).
  assert (0 <= best_idx < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [Hvalid _]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure_split_goal_3 : find_max_partial_solve_wit_7_pure_split_goal_3.
Proof.
  pre_process.
  pose proof PreH21 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [_ [Hlen _]]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure_split_goal_4 : find_max_partial_solve_wit_7_pure_split_goal_4.
Proof.
  pre_process.
  pose proof PreH21 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hwf].
  specialize (Hwf best_idx).
  assert (0 <= best_idx < words_size_pre) by lia.
  specialize (Hwf H).
  destruct Hwf as [_ [_ [Hlen _]]].
  entailer!.
Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure : find_max_partial_solve_wit_7_pure.
Proof.
  unfold find_max_partial_solve_wit_7_pure.
  right.
  pre_process.
  pose proof PreH21 as Hwf_i.
  unfold rows_well_formed_158 in Hwf_i.
  destruct Hwf_i as [_ Hwf_i].
  specialize (Hwf_i i).
  assert (0 <= i < words_size_pre) by lia.
  specialize (Hwf_i H).
  destruct Hwf_i as [_ [Hvalid_i [Hlen_i _]]].
  pose proof PreH21 as Hwf_best.
  unfold rows_well_formed_158 in Hwf_best.
  destruct Hwf_best as [_ Hwf_best].
  specialize (Hwf_best best_idx).
  assert (0 <= best_idx < words_size_pre) by lia.
  specialize (Hwf_best H0).
  destruct Hwf_best as [_ [Hvalid_best [Hlen_best _]]].
  entailer!.
Qed.
