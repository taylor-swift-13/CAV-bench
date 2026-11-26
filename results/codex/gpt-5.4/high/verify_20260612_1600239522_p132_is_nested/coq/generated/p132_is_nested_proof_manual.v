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
From SimpleC.EE.CAV.verify_20260612_1600239522_p132_is_nested Require Import p132_is_nested_goal.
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
  match goal with
  | Hretval : retval = len |- _ => subst retval
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n" ))) # Int |-> len).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold subseq_state_prefix.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 = 91).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 0 |- _ => rewrite Hstate
    end.
    rewrite Hchar_l.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 <> 91).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Heqb : Z.eqb (Znth i l 0) 91 = false).
    { apply Z.eqb_neq. exact Hchar_l. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 0 |- _ => rewrite Hstate
    end.
    unfold subseq_step.
    rewrite Heqb.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 = 91).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 1 |- _ => rewrite Hstate
    end.
    rewrite Hchar_l.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 <> 91).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Heqb : Z.eqb (Znth i l 0) 91 = false).
    { apply Z.eqb_neq. exact Hchar_l. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 1 |- _ => rewrite Hstate
    end.
    unfold subseq_step.
    rewrite Heqb.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 = 93).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 2 |- _ => rewrite Hstate
    end.
    rewrite Hchar_l.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 <> 93).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Heqb : Z.eqb (Znth i l 0) 93 = false).
    { apply Z.eqb_neq. exact Hchar_l. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 2 |- _ => rewrite Hstate
    end.
    unfold subseq_step.
    rewrite Heqb.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 = 93).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 3 |- _ => rewrite Hstate
    end.
    rewrite Hchar_l.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hchar_l : Znth i l 0 <> 93).
    { rewrite app_Znth1 in H by lia. exact H. }
    assert (Heqb : Z.eqb (Znth i l 0) 93 = false).
    { apply Z.eqb_neq. exact Hchar_l. }
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    match goal with
    | Hstate : state = 3 |- _ => rewrite Hstate
    end.
    unfold subseq_step.
    rewrite Heqb.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hi_lt : i < Zlength l) by lia.
    assert (Hstate4 : state = 4) by lia.
    assert (Hstep :
      subseq_state_prefix (i + 1) l =
      subseq_step (subseq_state_prefix i l) (Znth i l 0)).
    {
      unfold subseq_state_prefix.
      replace (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l)
        by (unfold sublist; simpl; reflexivity).
      replace (firstn (Z.to_nat i) l) with (sublist 0 i l)
        by (unfold sublist; simpl; reflexivity).
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      remember (sublist 0 i l) as pref eqn:Hpref.
      assert (Happ :
        forall s,
          subseq_state_list s (pref ++ Znth i l 0 :: nil) =
          subseq_step (subseq_state_list s pref) (Znth i l 0)).
      {
        clear Hpref.
        induction pref as [|a pref IH]; intros s; simpl.
        - reflexivity.
        - rewrite IH. reflexivity.
      }
      exact (Happ 0).
    }
    rewrite Hstep.
    match goal with
    | Hpref : state = subseq_state_prefix i l |- _ => rewrite <- Hpref
    end.
    rewrite Hstate4.
    vm_compute.
    reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_3 : p132_is_nested_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; assumption); try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (i = len) by lia.
    subst i.
    assumption.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      assert (Hfull : subseq_state_prefix len l = subseq_state_list 0 l).
      {
        unfold subseq_state_prefix.
        rewrite firstn_all2 by
          (match goal with
           | Hlen : Zlength l = len |- _ =>
               rewrite Zlength_correct in Hlen; lia
           end).
        reflexivity.
      }
      split.
      * intro Hfalse. discriminate Hfalse.
      * intro Hseq.
        match goal with
        | Hstate : state = subseq_state_prefix len l,
          Hneq : state <> 4 |- _ =>
            rewrite Hfull in Hstate;
            rewrite Hseq in Hstate;
            contradiction
        end.
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      assert (Hfull : subseq_state_prefix len l = subseq_state_list 0 l).
      {
        unfold subseq_state_prefix.
        rewrite firstn_all2 by
          (match goal with
           | Hlen : Zlength l = len |- _ =>
               rewrite Zlength_correct in Hlen; lia
           end).
        reflexivity.
      }
      split.
      * intro Hbool.
        match goal with
        | Hstate : state = subseq_state_prefix len l,
          Hfour : state = 4 |- _ =>
            rewrite Hfull in Hstate;
            rewrite Hfour in Hstate;
            symmetry;
            exact Hstate
        end.
      * intro Hseq.
        reflexivity.
Qed.
