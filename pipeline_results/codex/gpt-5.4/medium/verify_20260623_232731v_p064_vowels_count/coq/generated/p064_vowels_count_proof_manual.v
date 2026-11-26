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
From SimpleC.EE.CAV.verify_20260623_232731v_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n" ))) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold sublist.
      simpl.
      unfold count_basic_vowels.
      simpl.
      lia.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H16.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H14.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H12.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H10.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H8.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H7.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H9.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H11.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H13.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite H15.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        rewrite H.
        unfold is_basic_vowel.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H0 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H1 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H2 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H3 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H4 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H5 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H6 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H7 by lia.
      rewrite (app_Znth1 0 l (0 :: nil) i) in H8 by lia.
      rewrite H16.
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
      * rewrite Hstep.
        unfold is_basic_vowel.
        apply Z.eqb_neq in H8.
        apply Z.eqb_neq in H7.
        apply Z.eqb_neq in H6.
        apply Z.eqb_neq in H5.
        apply Z.eqb_neq in H4.
        apply Z.eqb_neq in H3.
        apply Z.eqb_neq in H2.
        apply Z.eqb_neq in H1.
        apply Z.eqb_neq in H0.
        apply Z.eqb_neq in H.
        rewrite H, H0, H1, H2, H3, H4, H5, H6, H7, H8.
        simpl.
        lia.
      * rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
Qed. 

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H8 by exact (eq_sym H6).
      rewrite H8.
      unfold vowels_count_spec.
      assert (Hlast : Znth (len - 1) l 0 = 121).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H by lia.
        exact H.
      }
      assert (Hl : l = sublist 0 (len - 1) l ++ Znth (len - 1) l 0 :: nil).
      {
        rewrite <- (sublist_self l len) at 1 by exact (eq_sym H6).
        rewrite (sublist_split 0 len (len - 1) l) by lia.
        assert (Hsingle : sublist (len - 1) len l = Znth (len - 1) l 0 :: nil).
        {
          replace (sublist (len - 1) len l) with (sublist (len - 1) ((len - 1) + 1) l).
          2: { f_equal; lia. }
          rewrite (sublist_single 0 (len - 1) l) by lia.
          reflexivity.
        }
        rewrite Hsingle.
        reflexivity.
      }
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      rewrite Hl.
      rewrite Hstep.
      unfold ends_with_terminal_y, is_terminal_y, is_basic_vowel.
      rewrite rev_app_distr.
      simpl.
      rewrite Hlast.
      simpl.
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H8 by exact (eq_sym H6).
      rewrite H8.
      assert (Hlo_gen : forall xs, 0 <= count_basic_vowels xs).
      {
        intro xs.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - destruct (is_basic_vowel a).
          * apply Z.add_nonneg_nonneg; [lia | exact IH].
          * exact IH.
      }
      pose proof (Hlo_gen l) as Hlo.
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      assert (Hlast : Znth (len - 1) l 0 = 121).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H by lia.
        exact H.
      }
      assert (Hl : l = sublist 0 (len - 1) l ++ Znth (len - 1) l 0 :: nil).
      {
        rewrite <- (sublist_self l len) at 1 by exact (eq_sym H6).
        rewrite (sublist_split 0 len (len - 1) l) by lia.
        assert (Hsingle : sublist (len - 1) len l = Znth (len - 1) l 0 :: nil).
        {
          replace (sublist (len - 1) len l) with (sublist (len - 1) ((len - 1) + 1) l).
          2: { f_equal; lia. }
          rewrite (sublist_single 0 (len - 1) l) by lia.
          reflexivity.
        }
        rewrite Hsingle.
        reflexivity.
      }
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      rewrite (sublist_self l len) in H8 by exact (eq_sym H6).
      assert (Hcount_prefix : count = count_basic_vowels (sublist 0 (len - 1) l)).
      {
        rewrite Hl in H8.
        rewrite Hstep in H8.
        rewrite Hlast in H8.
        unfold is_basic_vowel in H8.
        simpl in H8.
        lia.
      }
      assert (Hbound_hi : forall xs, count_basic_vowels xs <= Zlength xs).
      {
        intro xs.
        induction xs as [|a xs IH]; simpl.
        - exact (Z.le_refl 0).
        - destruct (is_basic_vowel a) eqn:Ha.
          + rewrite Zlength_cons.
            lia.
          + rewrite Zlength_cons.
            lia.
      }
      pose proof (Hbound_hi (sublist 0 (len - 1) l)) as Hpre.
      assert (Hprelen : Zlength (sublist 0 (len - 1) l) = len - 1).
      { rewrite Zlength_sublist; lia. }
      rewrite Hcount_prefix.
      rewrite Hprelen in Hpre.
      lia.
Qed. 

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      rewrite H9.
      unfold vowels_count_spec.
      assert (Hlast : Znth (len - 1) l 0 = 89).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H by lia.
        exact H.
      }
      assert (Hl : l = sublist 0 (len - 1) l ++ Znth (len - 1) l 0 :: nil).
      {
        rewrite <- (sublist_self l len) at 1 by exact (eq_sym H7).
        rewrite (sublist_split 0 len (len - 1) l) by lia.
        assert (Hsingle : sublist (len - 1) len l = Znth (len - 1) l 0 :: nil).
        {
          replace (sublist (len - 1) len l) with (sublist (len - 1) ((len - 1) + 1) l).
          2: { f_equal; lia. }
          rewrite (sublist_single 0 (len - 1) l) by lia.
          reflexivity.
        }
        rewrite Hsingle.
        reflexivity.
      }
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      rewrite Hl.
      rewrite Hstep.
      unfold ends_with_terminal_y, is_terminal_y, is_basic_vowel.
      rewrite rev_app_distr.
      simpl.
      rewrite Hlast.
      simpl.
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      rewrite H9.
      assert (Hbound : forall xs, 0 <= count_basic_vowels xs <= Zlength xs).
      {
        induction xs as [|a xs IH]; simpl.
        - compute; lia.
        - destruct IH as [IHlo IHhi].
          destruct (is_basic_vowel a); lia.
      }
      pose proof (Hbound l) as [Hlo _].
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      assert (Hlast : Znth (len - 1) l 0 = 89).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H by lia.
        exact H.
      }
      assert (Hl : l = sublist 0 (len - 1) l ++ Znth (len - 1) l 0 :: nil).
      {
        rewrite <- (sublist_self l len) at 1 by exact (eq_sym H7).
        rewrite (sublist_split 0 len (len - 1) l) by lia.
        assert (Hsingle : sublist (len - 1) len l = Znth (len - 1) l 0 :: nil).
        {
          replace (sublist (len - 1) len l) with (sublist (len - 1) ((len - 1) + 1) l).
          2: { f_equal; lia. }
          rewrite (sublist_single 0 (len - 1) l) by lia.
          reflexivity.
        }
        rewrite Hsingle.
        reflexivity.
      }
      assert (Hstep : forall prefix x,
        count_basic_vowels (prefix ++ x :: nil) =
        count_basic_vowels prefix + (if is_basic_vowel x then 1 else 0)).
      {
        induction prefix as [|a prefix IH]; intros x; simpl.
        - destruct (is_basic_vowel x); lia.
        - rewrite IH. destruct (is_basic_vowel a); lia.
      }
      assert (Hbound : forall xs, 0 <= count_basic_vowels xs <= Zlength xs).
      {
        induction xs as [|a xs IH]; simpl.
        - compute; lia.
        - destruct IH as [IHlo IHhi].
          destruct (is_basic_vowel a); lia.
      }
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      assert (Hcount_prefix : count = count_basic_vowels (sublist 0 (len - 1) l)).
      {
        rewrite Hl in H9.
        rewrite Hstep in H9.
        rewrite Hlast in H9.
        unfold is_basic_vowel in H9.
        simpl in H9.
        lia.
      }
      pose proof (Hbound (sublist 0 (len - 1) l)) as [_ Hpre].
      assert (Hprelen : Zlength (sublist 0 (len - 1) l) = len - 1).
      { rewrite Zlength_sublist; lia. }
      rewrite Hcount_prefix.
      rewrite Hprelen in Hpre.
      lia.
Qed. 

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assert (Hlen0 : len = 0) by lia.
      subst len.
      assert (Hi0 : i = 0) by lia.
      subst i.
      destruct l as [|a l'].
      * simpl in H8.
        unfold vowels_count_spec, ends_with_terminal_y in *.
        simpl in *.
        lia.
      * simpl in H6.
        lia.
    + dump_pre_spatial.
      assert (Hlen0 : len = 0) by lia.
      subst len.
      assert (Hi0 : i = 0) by lia.
      subst i.
      destruct l as [|a l'].
      * simpl in H8. lia.
      * simpl in H6. lia.
    + dump_pre_spatial.
      assert (Hlen0 : len = 0) by lia.
      subst len.
      assert (Hi0 : i = 0) by lia.
      subst i.
      destruct l as [|a l'].
      * simpl in H8. lia.
      * simpl in H6. lia.
Qed. 

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      rewrite H9.
      unfold vowels_count_spec.
      assert (Hneq89 : Znth (len - 1) l 0 <> 89).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H by lia.
        exact H.
      }
      assert (Hneq121 : Znth (len - 1) l 0 <> 121).
      {
        rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by lia.
        exact H0.
      }
      assert (Hl : l = sublist 0 (len - 1) l ++ Znth (len - 1) l 0 :: nil).
      {
        rewrite <- (sublist_self l len) at 1 by exact (eq_sym H7).
        rewrite (sublist_split 0 len (len - 1) l) by lia.
        assert (Hsingle : sublist (len - 1) len l = Znth (len - 1) l 0 :: nil).
        {
          replace (sublist (len - 1) len l) with (sublist (len - 1) ((len - 1) + 1) l).
          2: { f_equal; lia. }
          rewrite (sublist_single 0 (len - 1) l) by lia.
          reflexivity.
        }
        rewrite Hsingle.
        reflexivity.
      }
      rewrite Hl.
      unfold ends_with_terminal_y, is_terminal_y.
      rewrite rev_app_distr.
      simpl.
      apply Z.eqb_neq in Hneq121.
      apply Z.eqb_neq in Hneq89.
      rewrite Hneq121, Hneq89.
      simpl.
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      rewrite H9.
      assert (Hbound : forall xs, 0 <= count_basic_vowels xs <= Zlength xs).
      {
        induction xs as [|a xs IH]; simpl.
        - compute; lia.
        - destruct IH as [IHlo IHhi].
          destruct (is_basic_vowel a); lia.
      }
      pose proof (Hbound l) as [Hlo _].
      lia.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite (sublist_self l len) in H9 by exact (eq_sym H7).
      rewrite H9.
      assert (Hbound : forall xs, 0 <= count_basic_vowels xs <= Zlength xs).
      {
        induction xs as [|a xs IH]; simpl.
        - compute; lia.
        - destruct IH as [IHlo IHhi].
          destruct (is_basic_vowel a); lia.
      }
      pose proof (Hbound l) as [_ Hhi].
      rewrite H7 in Hhi.
      lia.
Qed. 
