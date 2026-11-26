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
From SimpleC.EE.CAV.proof_20260625_10295010786_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&( "n" ))) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold subseq_state_prefix. simpl. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H2; lia).
      assert (Hchr_l : Znth i l 0 = 91).
      {
        rewrite <- H.
        rewrite app_Znth1 by exact Hi_range.
        reflexivity.
      }
      rewrite <- H8.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      rewrite Hchr_l.
      simpl.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H2; lia).
      assert (Hchr_l : Znth i l 0 <> 91).
      {
        intro Heq.
        apply H.
        rewrite app_Znth1 by exact Hi_range.
        exact Heq.
      }
      rewrite <- H8.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      destruct (Z.eqb_spec (Znth i l 0) 91); [contradiction|].
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H3; lia).
      assert (Hchr_l : Znth i l 0 = 91).
      {
        rewrite <- H.
        rewrite app_Znth1 by exact Hi_range.
        reflexivity.
      }
      rewrite <- H9.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      rewrite Hchr_l.
      simpl.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H3; lia).
      assert (Hchr_l : Znth i l 0 <> 91).
      {
        intro Heq.
        apply H.
        rewrite app_Znth1 by exact Hi_range.
        exact Heq.
      }
      rewrite <- H9.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      destruct (Z.eqb_spec (Znth i l 0) 91); [contradiction|].
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H4; lia).
      assert (Hchr_l : Znth i l 0 = 93).
      {
        rewrite <- H.
        rewrite app_Znth1 by exact Hi_range.
        reflexivity.
      }
      rewrite <- H10.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      rewrite Hchr_l.
      simpl.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H4; lia).
      assert (Hchr_l : Znth i l 0 <> 93).
      {
        intro Heq.
        apply H.
        rewrite app_Znth1 by exact Hi_range.
        exact Heq.
      }
      rewrite <- H10.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      destruct (Z.eqb_spec (Znth i l 0) 93); [contradiction|].
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H5; lia).
      assert (Hchr_l : Znth i l 0 = 93).
      {
        rewrite <- H.
        rewrite app_Znth1 by exact Hi_range.
        reflexivity.
      }
      rewrite <- H11.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      rewrite Hchr_l.
      simpl.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H5; lia).
      assert (Hchr_l : Znth i l 0 <> 93).
      {
        intro Heq.
        apply H.
        rewrite app_Znth1 by exact Hi_range.
        exact Heq.
      }
      rewrite <- H11.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      destruct (Z.eqb_spec (Znth i l 0) 93); [contradiction|].
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep_append :
        forall st prefix x,
          subseq_state_list st (prefix ++ x :: nil) =
          subseq_step (subseq_state_list st prefix) x).
      {
        intros st prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      assert (Hi_range : 0 <= i < Zlength l) by (rewrite H4; lia).
      rewrite <- H10.
      unfold subseq_state_prefix.
      change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
      change (firstn (Z.to_nat i) l) with (sublist 0 i l).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single i l) by exact Hi_range.
      rewrite Hstep_append.
      assert (state = 4) by lia.
      rewrite H11.
      simpl.
      destruct (Z.eqb_spec (Znth i l 0) 93); reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      split.
      * intros Hfalse. discriminate.
      * intros Hspec.
        assert (i = len) by lia.
        subst i.
        rewrite <- H8 in Hspec.
        unfold subseq_state_prefix in Hspec.
        rewrite firstn_all2 in Hspec.
        2: {
          rewrite <- Zlength_correct.
          rewrite H2.
          lia.
        }
        assert (False) by auto.
        contradiction.
    + cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      split.
      * intros _.
        assert (i = len) by lia.
        subst i.
        rewrite <- H8.
        unfold subseq_state_prefix.
        rewrite firstn_all2.
        2: {
          rewrite <- Zlength_correct.
          rewrite H2.
          lia.
        }
        reflexivity.
      * intros _. reflexivity.
    + cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
Qed.
