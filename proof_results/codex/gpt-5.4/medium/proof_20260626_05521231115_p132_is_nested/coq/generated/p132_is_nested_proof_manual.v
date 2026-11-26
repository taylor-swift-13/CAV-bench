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
From SimpleC.EE.CAV.proof_20260626_05521231115_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel ((( &( "n" ) )) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold subseq_state_prefix.
      simpl.
      reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 = 91).
    {
      rewrite <- H.
      unfold Znth.
      rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H8.
    rewrite H0.
    unfold subseq_step.
    simpl.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 <> 91).
    {
      intro Hc.
      apply H.
      unfold Znth.
      rewrite app_nth1.
      - exact Hc.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H8.
    rewrite H0.
    unfold subseq_step.
    simpl.
    apply Z.eqb_neq in Hchr.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 = 91).
    {
      rewrite <- H.
      unfold Znth.
      rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H9.
    rewrite H0.
    unfold subseq_step.
    simpl.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 <> 91).
    {
      intro Hc.
      apply H.
      unfold Znth.
      rewrite app_nth1.
      - exact Hc.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H9.
    rewrite H0.
    unfold subseq_step.
    simpl.
    apply Z.eqb_neq in Hchr.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 = 93).
    {
      rewrite <- H.
      unfold Znth.
      rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H10.
    rewrite H0.
    unfold subseq_step.
    simpl.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 <> 93).
    {
      intro Hc.
      apply H.
      unfold Znth.
      rewrite app_nth1.
      - exact Hc.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H10.
    rewrite H0.
    unfold subseq_step.
    simpl.
    apply Z.eqb_neq in Hchr.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 = 93).
    {
      rewrite <- H.
      unfold Znth.
      rewrite app_nth1.
      - reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H11.
    rewrite H0.
    unfold subseq_step.
    simpl.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hchr : Znth i l 0 <> 93).
    {
      intro Hc.
      apply H.
      unfold Znth.
      rewrite app_nth1.
      - exact Hc.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    rewrite Hsplit.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- H11.
    rewrite H0.
    unfold subseq_step.
    simpl.
    apply Z.eqb_neq in Hchr.
    rewrite Hchr.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Happ : forall st xs y,
      subseq_state_list st (xs ++ y :: nil) = subseq_step (subseq_state_list st xs) y).
    {
      intros st xs y.
      revert st.
      induction xs as [| a xs IH]; intros st; simpl.
      - reflexivity.
      - rewrite IH. reflexivity.
    }
    assert (Hmid : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    {
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      reflexivity.
    }
    assert (Hstate4 : state = 4) by lia.
    assert (Hprefix4 : 4 = subseq_state_list 0 (firstn (Z.to_nat i) l)).
    { rewrite <- Hstate4. unfold subseq_state_prefix in H10. exact H10. }
    subst state.
    unfold subseq_state_prefix in *.
    replace (subseq_state_list 0 (firstn (Z.to_nat (i + 1)) l))
      with (subseq_state_list 0 (sublist 0 (i + 1) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite Hmid.
    rewrite Happ.
    replace (subseq_state_list 0 (sublist 0 i l))
      with (subseq_state_list 0 (firstn (Z.to_nat i) l)).
    2:{ unfold sublist. simpl. reflexivity. }
    rewrite <- Hprefix4.
    unfold subseq_step.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split; [assumption|].
    unfold problem_132_spec, bool_of.
    assert (Hi : i = len) by lia.
    assert (Hfinal : subseq_state_list 0 l = state).
    {
      subst i.
      unfold subseq_state_prefix in H7.
      rewrite firstn_all2 in H7.
      - symmetry. exact H7.
      - apply Nat2Z.inj_le.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    simpl.
    split; [discriminate | intro Heq; rewrite Hfinal in Heq; contradiction].
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split; [assumption|].
    unfold problem_132_spec, bool_of.
    assert (Hi : i = len) by lia.
    assert (Hfinal : subseq_state_list 0 l = 4).
    {
      subst i.
      unfold subseq_state_prefix in H7.
      rewrite firstn_all2 in H7.
      - rewrite <- H7. exact H.
      - apply Nat2Z.inj_le.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    simpl.
    split.
    + intros _. exact Hfinal.
    + intros _. reflexivity.
Qed.
