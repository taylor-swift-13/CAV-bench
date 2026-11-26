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
From SimpleC.EE.CAV.verify_20260722_0706337323_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Require Import SimpleC.EE.CAV.verify_20260722_0706337323_p132_is_nested.p132_is_nested_lib.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (&("n") # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. symmetry. apply subseq_state_prefix_zero.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H2; exact H1).
      rewrite (subseq_state_prefix_step i l H3 Hlt).
      rewrite <- H7, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H3 | exact Hlt]).
      rewrite HZ in H.
      rewrite H.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H2; exact H1).
      rewrite (subseq_state_prefix_step i l H3 Hlt).
      rewrite <- H7, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H3 | exact Hlt]).
      rewrite HZ in H.
      assert (Hne : Z.eqb (Znth i l 0) 91 = false) by (apply Z.eqb_neq; exact H).
      unfold subseq_step. rewrite Hne. cbn. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H3; exact H2).
      rewrite (subseq_state_prefix_step i l H4 Hlt).
      rewrite <- H8, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H4 | exact Hlt]).
      rewrite HZ in H.
      rewrite H.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H3; exact H2).
      rewrite (subseq_state_prefix_step i l H4 Hlt).
      rewrite <- H8, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H4 | exact Hlt]).
      rewrite HZ in H.
      assert (Hne : Z.eqb (Znth i l 0) 91 = false) by (apply Z.eqb_neq; exact H).
      unfold subseq_step. rewrite Hne. cbn. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H4; exact H3).
      rewrite (subseq_state_prefix_step i l H5 Hlt).
      rewrite <- H9, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H5 | exact Hlt]).
      rewrite HZ in H.
      rewrite H.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H4; exact H3).
      rewrite (subseq_state_prefix_step i l H5 Hlt).
      rewrite <- H9, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H5 | exact Hlt]).
      rewrite HZ in H.
      assert (Hne : Z.eqb (Znth i l 0) 93 = false) by (apply Z.eqb_neq; exact H).
      unfold subseq_step. rewrite Hne. cbn. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H5; exact H4).
      rewrite (subseq_state_prefix_step i l H6 Hlt).
      rewrite <- H10, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H6 | exact Hlt]).
      rewrite HZ in H.
      rewrite H.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H5; exact H4).
      rewrite (subseq_state_prefix_step i l H6 Hlt).
      rewrite <- H10, H0.
      assert (HZ : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; split; [exact H6 | exact Hlt]).
      rewrite HZ in H.
      assert (Hne : Z.eqb (Znth i l 0) 93 = false) by (apply Z.eqb_neq; exact H).
      unfold subseq_step. rewrite Hne. cbn. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hlt : i < Zlength l) by (rewrite H4; exact H3).
      rewrite (subseq_state_prefix_step i l H5 Hlt).
      rewrite <- H9.
      assert (Hrange : 0 <= state <= 4) by (rewrite H9; apply subseq_state_prefix_range; exact H5).
      assert (H4eq : state = 4) by lia.
      rewrite H4eq.
      reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      assert (Hi : i = Zlength l) by (rewrite H1; lia).
      rewrite Hi in H6.
      rewrite subseq_state_prefix_full in H6.
      split.
      * intros Hf. cbn in Hf. discriminate.
      * intros H4'. exfalso. apply H. rewrite H6. exact H4'.
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      assert (Hi : i = Zlength l) by (rewrite H1; lia).
      rewrite Hi in H6.
      rewrite subseq_state_prefix_full in H6.
      split.
      * intros _. rewrite <- H6. exact H.
      * intros _. reflexivity.
Qed.
