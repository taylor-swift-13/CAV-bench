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
From SimpleC.EE.CAV.verify_20260626_03074010173_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

(* ===== Helper Lemmas ===== *)

Lemma subseq_state_list_app : forall (s : Z) (l1 l2 : list Z),
  subseq_state_list s (l1 ++ l2) = subseq_state_list (subseq_state_list s l1) l2.
Proof.
  intros s l1. generalize dependent s.
  induction l1 as [| a l1' IH]; intros s l2.
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma subseq_state_list_single : forall (s c : Z),
  subseq_state_list s (c :: nil) = subseq_step s c.
Proof.
  intros. simpl. reflexivity.
Qed.

Lemma firstn_S_decompose : forall (n : nat) (l : list Z),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l 0 :: nil).
Proof.
  induction n; intros l H.
  - destruct l.
    + simpl. inversion H.
    + simpl. reflexivity.
  - destruct l.
    + simpl. inversion H.
    + simpl. f_equal. apply IHn. simpl in H. lia.
Qed.

Lemma nth_app_left_local : forall (n : nat) (l l' : list Z) (d : Z),
  (n < length l)%nat -> nth n (l ++ l') d = nth n l d.
Proof.
  induction n; intros l l' d H.
  - destruct l. + simpl. inversion H. + simpl. reflexivity.
  - destruct l. + simpl. inversion H. + simpl. apply IHn. simpl in H. lia.
Qed.

Lemma subseq_state_prefix_step : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  subseq_state_prefix (i + 1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0).
Proof.
  intros i l Hi Hlen. unfold subseq_state_prefix, Znth.
  assert (Hpos : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia. rewrite Hpos.
  assert (Hn : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hlen; lia).
  rewrite firstn_S_decompose by assumption.
  rewrite subseq_state_list_app, subseq_state_list_single. reflexivity.
Qed.

Lemma subseq_state_prefix_full : forall (len : Z) (l : list Z),
  Zlength l = len -> 0 <= len -> subseq_state_prefix len l = subseq_state_list 0 l.
Proof.
  intros len l Hlen Hpos. unfold subseq_state_prefix.
  assert (Hnat : Z.to_nat len = length l) by (rewrite Zlength_correct in Hlen; lia).
  rewrite Hnat, firstn_all. reflexivity.
Qed.

Lemma Znth_app_tail_eq : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l -> Znth i (l ++ (0 :: nil)) 0 = Znth i l 0.
Proof.
  intros i l Hi Hlen. unfold Znth.
  assert (Hn : (Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hlen; lia).
  apply nth_app_left_local. exact Hn.
Qed.

(* ===== Witness Proofs ===== *)

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process; subst. split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold subseq_state_prefix. simpl. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d = 91, Hst : ?s = 0,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst; rewrite Hchr;
        unfold subseq_step; simpl; reflexivity
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d <> 91, Hst : ?s = 0,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst;
        unfold subseq_step; simpl;
        destruct (Z.eqb (Znth i l 0) 91) eqn:Heq;
        [ exfalso; apply Hchr; apply Z.eqb_eq; exact Heq | reflexivity ]
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d = 91, Hst : ?s = 1,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst; rewrite Hchr;
        unfold subseq_step; simpl; reflexivity
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d <> 91, Hst : ?s = 1,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst;
        unfold subseq_step; simpl;
        destruct (Z.eqb (Znth i l 0) 91) eqn:Heq;
        [ exfalso; apply Hchr; apply Z.eqb_eq; exact Heq | reflexivity ]
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d = 93, Hst : ?s = 2,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst; rewrite Hchr;
        unfold subseq_step; simpl; reflexivity
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d <> 93, Hst : ?s = 2,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst;
        unfold subseq_step; simpl;
        destruct (Z.eqb (Znth i l 0) 93) eqn:Heq;
        [ exfalso; apply Hchr; apply Z.eqb_eq; exact Heq | reflexivity ]
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d = 93, Hst : ?s = 3,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst; rewrite Hchr;
        unfold subseq_step; simpl; reflexivity
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hchr : Znth ?i (?l ++ ?z2 :: nil) ?d <> 93, Hst : ?s = 3,
        Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (Znth_app_tail_eq i l Hi Hilt) in Hchr;
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        rewrite <- Hsp; rewrite Hst;
        unfold subseq_step; simpl;
        destruct (Z.eqb (Znth i l 0) 93) eqn:Heq;
        [ exfalso; apply Hchr; apply Z.eqb_eq; exact Heq | reflexivity ]
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption. + dump_pre_spatial. lia.
    + dump_pre_spatial. lia. + dump_pre_spatial. assumption. + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hsp : ?s = subseq_state_prefix ?i ?l, Hlt : ?i < ?n,
        Hzl : Zlength ?l = ?n, Hi : ?z <= ?i,
        Hne0 : ?s <> 0, Hne1 : ?s <> 1, Hne2 : ?s <> 2, Hne3 : ?s <> 3,
        Hsge : ?z3 <= ?s, Hsle : ?s <= 4 |- _ =>
        assert (Hilt : i < Zlength l) by (rewrite Hzl; exact Hlt);
        rewrite (subseq_state_prefix_step i l Hi Hilt);
        assert (Hs4 : s = 4) by lia;
        rewrite <- Hsp; rewrite Hs4;
        unfold subseq_step; simpl; reflexivity
      end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      (* H: state<>4, H0: i>=len, H1: Zlength l=len, H2: 0<=len, H5: i<=len, H8: state=prefix *)
      assert (Hi : i = len) by lia. rewrite Hi in H8.
      rewrite (subseq_state_prefix_full len l H1 H2) in H8.
      unfold problem_132_spec, bool_of. split; intros Hc.
      * discriminate Hc.
      * exfalso. apply H. rewrite H8. exact Hc.
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      (* H: state=4, H0: i>=len, H1: Zlength l=len, H2: 0<=len, H5: i<=len, H8: state=prefix *)
      assert (Hi : i = len) by lia. rewrite Hi in H8.
      rewrite (subseq_state_prefix_full len l H1 H2) in H8.
      unfold problem_132_spec, bool_of. split; intros Hc.
      * rewrite <- H8. exact H.
      * reflexivity.
Qed.
