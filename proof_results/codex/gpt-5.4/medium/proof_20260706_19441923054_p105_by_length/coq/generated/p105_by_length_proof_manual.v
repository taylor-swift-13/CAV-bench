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
From SimpleC.EE.CAV.proof_20260706_19441923054_p105_by_length Require Import p105_by_length_goal.
From SimpleC.EE.CAV.proof_20260706_19441923054_p105_by_length Require Import p105_by_length_proof_auto.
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
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_2 : by_length_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_3 : by_length_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_4 : by_length_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_5 : by_length_entail_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_6 : by_length_entail_wit_1_split_goal_6.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_7 : by_length_entail_wit_1_split_goal_7.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_8 : by_length_entail_wit_1_split_goal_8.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_9 : by_length_entail_wit_1_split_goal_9.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_10 : by_length_entail_wit_1_split_goal_10.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1_split_goal_spatial : by_length_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_1 : by_length_entail_wit_1.
Proof.
  pre_process.
  pose proof digit_payloads_string_safe_105_proof as Hsafe.
  entailer!.
  all: try (unfold digit_ptr_105, digit_literal_105,
              one_literal_105, two_literal_105, three_literal_105,
              four_literal_105, five_literal_105, six_literal_105,
              seven_literal_105, eight_literal_105, nine_literal_105;
            simpl; lia).
  unfold digit_literals_heap_105, all_digit_literals_105.
  sep_apply_l_atomic (nine_lit_to_store_105 LitMap).
  sep_apply_l_atomic (eight_lit_to_store_105 LitMap).
  sep_apply_l_atomic (seven_lit_to_store_105 LitMap).
  sep_apply_l_atomic (six_lit_to_store_105 LitMap).
  sep_apply_l_atomic (five_lit_to_store_105 LitMap).
  sep_apply_l_atomic (four_lit_to_store_105 LitMap).
  sep_apply_l_atomic (three_lit_to_store_105 LitMap).
  sep_apply_l_atomic (two_lit_to_store_105 LitMap).
  sep_apply_l_atomic (one_lit_to_store_105 LitMap).
  cancel.
  unfold one_literal_105.
  simpl.
  cancel.
Qed.

Lemma proof_of_by_length_entail_wit_2_split_goal_1 : by_length_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_2 : by_length_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2_split_goal_spatial : by_length_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_2 : by_length_entail_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 arr_size_pre).
  rewrite (IntArray.seg_empty retval_3 0 0).
  cancel.
  entailer!.
Qed.

Lemma proof_of_by_length_entail_wit_3_split_goal_1 : by_length_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_2 : by_length_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3_split_goal_spatial : by_length_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_3 : by_length_entail_wit_3.
Proof.
  pre_process.
  Exists (tmp_l_2 ++ (Znth i input_l 0 :: nil)).
  entailer!.
  - rewrite copy_prefix_105_snoc by lia.
    rewrite PreH24.
    reflexivity.
  - rewrite Zlength_app.
    rewrite PreH23.
    rewrite Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_by_length_entail_wit_4_split_goal_spatial : by_length_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_4 : by_length_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Htmp : tmp_l = input_l).
  {
    rewrite PreH24.
    unfold copy_prefix_105.
    rewrite sublist_self by lia.
    reflexivity.
  }
  subst tmp_l.
  entailer!.
  rewrite <- PreH18.
  cancel.
Qed.

Lemma proof_of_by_length_entail_wit_5_split_goal_1 : by_length_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_2 : by_length_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_3 : by_length_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5_split_goal_spatial : by_length_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_by_length_entail_wit_5 : by_length_entail_wit_5.
Proof.
  pre_process.
  assert (Hsorted_full : sorted_l_2 = sorted_full_l).
  {
    rewrite <- PreH7.
    rewrite PreH2.
    apply sublist_self.
    lia.
  }
  Exists sorted_full_l.
  entailer!.
  - destruct PreH27 as [_ Hinput_range].
    eapply int_range_list_105_perm.
    + exact Hinput_range.
    + rewrite <- Hsorted_full.
      exact PreH9.
  - rewrite <- Hsorted_full.
    exact PreH9.
  - rewrite <- Hsorted_full.
    exact PreH8.
Qed.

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
