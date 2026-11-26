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
From SimpleC.EE.CAV.verify_20260721_0257444247_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

(* ===== Safety witnesses: integer overflow for numdigit/numdot increments ===== *)

Lemma proof_of_p141_file_name_check_safety_wit_141 : p141_file_name_check_safety_wit_141.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hcb : forall (f : Z -> bool) (m : list Z), 0 <= count_by_zb f m /\ count_by_zb f m <= Zlength m).
    { intros f m. induction m as [| x ms IH].
      - cbn [count_by_zb]. split. + lia. + apply Zlength_nonneg.
      - cbn [count_by_zb]. rewrite Zlength_cons. destruct (f x); destruct IH; split; lia. }
    assert (Hsub : Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
    assert (Hnd : 0 <= numdigit /\ numdigit <= i).
    { match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
      unfold digit_count_upto. destruct (Hcb is_digit_zb (sublist 0 i l)) as [Hc1 Hc2].
      rewrite Hsub in Hc2. split; lia. }
    destruct Hnd. lia.
  - dump_pre_spatial.
    assert (Hcb : forall (f : Z -> bool) (m : list Z), 0 <= count_by_zb f m).
    { intros f m. induction m as [| x ms IH].
      - cbn [count_by_zb]. lia.
      - cbn [count_by_zb]. destruct (f x); lia. }
    assert (Hsub : Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
    assert (Hnd : 0 <= numdigit).
    { match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H end.
      unfold digit_count_upto. apply Hcb. }
    lia.
Qed.

Lemma proof_of_p141_file_name_check_safety_wit_148 : p141_file_name_check_safety_wit_148.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hcb : forall (f : Z -> bool) (m : list Z), 0 <= count_by_zb f m /\ count_by_zb f m <= Zlength m).
    { intros f m. induction m as [| x ms IH].
      - cbn [count_by_zb]. split. + lia. + apply Zlength_nonneg.
      - cbn [count_by_zb]. rewrite Zlength_cons. destruct (f x); destruct IH; split; lia. }
    assert (Hsub : Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
    assert (Hnd : 0 <= numdot /\ numdot <= i).
    { match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
      unfold dot_count_upto. destruct (Hcb is_dot_zb (sublist 0 i l)) as [Hc1 Hc2].
      rewrite Hsub in Hc2. split; lia. }
    destruct Hnd. lia.
  - dump_pre_spatial.
    assert (Hcb : forall (f : Z -> bool) (m : list Z), 0 <= count_by_zb f m).
    { intros f m. induction m as [| x ms IH].
      - cbn [count_by_zb]. lia.
      - cbn [count_by_zb]. destruct (f x); lia. }
    assert (Hsub : Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
    assert (Hnd : 0 <= numdot).
    { match goal with H : numdot = dot_count_upto i l |- _ => rewrite H end.
      unfold dot_count_upto. apply Hcb. }
    lia.
Qed.

(* ===== Loop initialization entailment witnesses (6 paths: alpha {upper,lower} x suffix {txt,exe,dll}) ===== *)

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. left. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. right. right. unfold suffix_dll.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. right. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. right. right. unfold suffix_dll.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. left. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. left. unfold suffix_txt.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. right. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. left. unfold suffix_txt.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. left. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. right. left. unfold suffix_exe.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - rewrite (logic_equiv_sepcon_comm (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)) (&( "n") # Int |-> len)).
    apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
      unfold is_alpha. right. split; rewrite <- Happ; lia.
    + dump_pre_spatial.
      unfold suffix_ok. right. left. unfold suffix_exe.
      repeat split;
        match goal with
        | |- context[Znth (Zlength l - ?k) l 0] =>
            assert (Hk : Zlength l - k = len - k) by lia;
            rewrite Hk;
            assert (Happ : Znth (len - k) (app l (cons 0 nil)) 0 = Znth (len - k) l 0) by (apply app_Znth1; lia);
            rewrite <- Happ; assumption
        end.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold digit_count_upto. simpl. reflexivity.
    + dump_pre_spatial. unfold dot_count_upto. simpl. reflexivity.
Qed.

(* ===== Loop step entailment witnesses (4 paths) ===== *)

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : digit_count_upto (i + 1) l = digit_count_upto i l + (if is_digit_zb (Znth i l 0) then 1 else 0)).
      { unfold digit_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_digit_zb (Znth i l 0) = false).
      { unfold is_digit_zb. apply andb_false_iff. left. apply Z.leb_gt. rewrite <- Happ. lia. }
      rewrite Hd. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : dot_count_upto (i + 1) l = dot_count_upto i l + (if is_dot_zb (Znth i l 0) then 1 else 0)).
      { unfold dot_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_dot_zb (Znth i l 0) = true) by (unfold is_dot_zb; apply Z.eqb_eq; rewrite <- Happ; lia).
      rewrite Hd. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : digit_count_upto (i + 1) l = digit_count_upto i l + (if is_digit_zb (Znth i l 0) then 1 else 0)).
      { unfold digit_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_digit_zb (Znth i l 0) = false).
      { unfold is_digit_zb. apply andb_false_iff. right. apply Z.leb_gt. rewrite <- Happ. lia. }
      rewrite Hd. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : dot_count_upto (i + 1) l = dot_count_upto i l + (if is_dot_zb (Znth i l 0) then 1 else 0)).
      { unfold dot_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_dot_zb (Znth i l 0) = false) by (unfold is_dot_zb; apply Z.eqb_neq; rewrite <- Happ; lia).
      rewrite Hd. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : digit_count_upto (i + 1) l = digit_count_upto i l + (if is_digit_zb (Znth i l 0) then 1 else 0)).
      { unfold digit_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_digit_zb (Znth i l 0) = false).
      { unfold is_digit_zb. apply andb_false_iff. left. apply Z.leb_gt. rewrite <- Happ. lia. }
      rewrite Hd. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : dot_count_upto (i + 1) l = dot_count_upto i l + (if is_dot_zb (Znth i l 0) then 1 else 0)).
      { unfold dot_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_dot_zb (Znth i l 0) = false) by (unfold is_dot_zb; apply Z.eqb_neq; rewrite <- Happ; lia).
      rewrite Hd. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - apply (derivable1_refl _).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : digit_count_upto (i + 1) l = digit_count_upto i l + (if is_digit_zb (Znth i l 0) then 1 else 0)).
      { unfold digit_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_digit_zb (Znth i l 0) = true).
      { unfold is_digit_zb. apply andb_true_iff. split; apply Z.leb_le; rewrite <- Happ; lia. }
      rewrite Hd. lia.
    + dump_pre_spatial.
      assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
      assert (Hcount_app : forall (f : Z -> bool) (l1 l2 : list Z), count_by_zb f (l1 ++ l2) = count_by_zb f l1 + count_by_zb f l2).
      { intros f l1. induction l1 as [| x xs IH]; intros; simpl; [lia | rewrite IH; lia]. }
      assert (Hstep : dot_count_upto (i + 1) l = dot_count_upto i l + (if is_dot_zb (Znth i l 0) then 1 else 0)).
      { unfold dot_count_upto. rewrite (sublist_split 0 (i + 1) i l) by lia. rewrite (sublist_single 0 i l) by lia.
        simpl. rewrite Hcount_app. simpl. lia. }
      rewrite Hstep.
      assert (Hd : is_dot_zb (Znth i l 0) = false) by (unfold is_dot_zb; apply Z.eqb_neq; rewrite <- Happ; lia).
      rewrite Hd. lia.
Qed.

(* ===== Post-loop return witnesses ===== *)

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks.
      left. split.
      * assert (Heq : Zlength l = i) by lia.
        repeat split; try assumption.
        -- lia.
        -- rewrite Heq.
           match goal with H : numdigit = digit_count_upto i l |- _ => rewrite <- H end.
           assumption.
        -- rewrite Heq.
           match goal with H : numdot = dot_count_upto i l |- _ => rewrite <- H end.
           assumption.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks.
      right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        assert (Heq : Zlength l = i) by lia.
        rewrite Heq in Hdot.
        match goal with H : numdot = dot_count_upto i l |- _ => rewrite H in Hdot end.
        lia.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks.
      right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        assert (Heq : Zlength l = i) by lia.
        rewrite Heq in Hdigit.
        match goal with H : numdigit = digit_count_upto i l |- _ => rewrite H in Hdigit end.
        lia.
      * reflexivity.
Qed.

(* ===== Pre-loop return witnesses: suffix failed (c0 != 46) ===== *)

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]].
        -- destruct Htxt as [Ha Hb Hc Hd].
           repeat match goal with
           | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
               let Happ' := fresh "Happ" in
               assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
               rewrite Happ' in H;
               let Hpos' := fresh "Hpos" in
               assert (Hpos' : Zlength l - k = len - k) by lia;
               rewrite Hpos' in H
           end; congruence.
        -- destruct Hexe as [Ha Hb Hc Hd];
           repeat match goal with
           | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
               let Happ' := fresh "Happ" in
               assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
               rewrite Happ' in H;
               let Hpos' := fresh "Hpos" in
               assert (Hpos' : Zlength l - k = len - k) by lia;
               rewrite Hpos' in H
           end; congruence.
        -- destruct Hdll as [Ha Hb Hc Hd];
           repeat match goal with
           | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
               let Happ' := fresh "Happ" in
               assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
               rewrite Happ' in H;
               let Hpos' := fresh "Hpos" in
               assert (Hpos' : Zlength l - k = len - k) by lia;
               rewrite Hpos' in H
           end; congruence.
      * reflexivity.
Qed.

(* wit_5 .. wit_19 share the same suffix-negation structure as wit_4. *)
Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        unfold suffix_ok in Hsuffix. destruct Hsuffix as [Htxt | [Hexe | Hdll]];
          (destruct Htxt as [Ha Hb Hc Hd] | destruct Hexe as [Ha Hb Hc Hd] | destruct Hdll as [Ha Hb Hc Hd]);
          repeat match goal with
          | H : Znth (Zlength l - ?k) l 0 = _ |- _ =>
              let Happ' := fresh "Happ" in
              assert (Happ' : Znth (Zlength l - k) (app l (cons 0 nil)) 0 = Znth (Zlength l - k) l 0) by (apply app_Znth1; lia);
              rewrite Happ' in H;
              let Hpos' := fresh "Hpos" in
              assert (Hpos' : Zlength l - k = len - k) by lia;
              rewrite Hpos' in H
          end; congruence.
      * reflexivity.
Qed.

(* ===== Pre-loop return witnesses: alpha failed (wit_20,21,22) ===== *)

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        exfalso. assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
        unfold is_alpha in Halpha. destruct Halpha as [[H1 H2] | [H1 H2]].
        -- rewrite <- Happ in *. lia.
        -- rewrite <- Happ in *. lia.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        exfalso. assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
        unfold is_alpha in Halpha. destruct Halpha as [[H1 H2] | [H1 H2]].
        -- rewrite <- Happ in *. lia.
        -- rewrite <- Happ in *. lia.
      * reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hf5 Halpha Hsuffix Hdigit Hdot].
        exfalso. assert (Happ : Znth 0 (app l (cons 0 nil)) 0 = Znth 0 l 0) by (apply app_Znth1; lia).
        unfold is_alpha in Halpha. destruct Halpha as [[H1 H2] | [H1 H2]].
        -- rewrite <- Happ in *. lia.
        -- rewrite <- Happ in *. lia.
      * reflexivity.
Qed.

(* ===== Pre-loop return witness: n < 5 (wit_23) ===== *)

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_141_spec, file_name_checks. right. split.
      * intro Hfnc. unfold file_name_checks in Hfnc. destruct Hfnc as [Hlen5 _]. lia.
      * reflexivity.
Qed.
