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
From SimpleC.EE.CAV.verify_20260620_21072519819_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; unfold count_upper_even_upto; simpl; auto; lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (HZnth : Znth i l 0 = 85).
      { rewrite <- H. symmetry. apply app_Znth1. lia. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H4, HZnth; simpl.
      unfold count_upper_even_upto in H10.
      rewrite <- H10; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (HZnth : Znth i l 0 = 73).
      { rewrite <- H. symmetry. apply app_Znth1. lia. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H2, HZnth; simpl.
      unfold count_upper_even_upto in H8.
      rewrite <- H8; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      match goal with
      | Hlenapp : Zlength (l ++ 0 :: nil) = len + 1 |- _ =>
          assert (Hlen : Zlength l = len) by
            (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia)
      end.
      assert (HZnth : Znth i l 0 = 65).
      { rewrite <- H.
        symmetry.
        apply app_Znth1.
        lia. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat.
      simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H0, HZnth.
      simpl.
      unfold count_upper_even_upto in H6.
      rewrite <- H6.
      lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (HZnth : Znth i l 0 = 69).
      { rewrite <- H. symmetry. apply app_Znth1. lia. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H1, HZnth; simpl.
      unfold count_upper_even_upto in H7.
      rewrite <- H7; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (HZnth : Znth i l 0 = 79).
      { rewrite <- H. symmetry. apply app_Znth1. lia. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H3, HZnth; simpl.
      unfold count_upper_even_upto in H9.
      rewrite <- H9; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (HZnth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
      { apply app_Znth1. lia. }
      assert (Hv85 : Z.eqb (Znth i l 0) 85 = false).
      { apply Z.eqb_neq. intro C. apply H. rewrite HZnth_app. exact C. }
      assert (Hv79 : Z.eqb (Znth i l 0) 79 = false).
      { apply Z.eqb_neq. intro C. apply H0. rewrite HZnth_app. exact C. }
      assert (Hv73 : Z.eqb (Znth i l 0) 73 = false).
      { apply Z.eqb_neq. intro C. apply H1. rewrite HZnth_app. exact C. }
      assert (Hv69 : Z.eqb (Znth i l 0) 69 = false).
      { apply Z.eqb_neq. intro C. apply H2. rewrite HZnth_app. exact C. }
      assert (Hv65 : Z.eqb (Znth i l 0) 65 = false).
      { apply Z.eqb_neq. intro C. apply H3. rewrite HZnth_app. exact C. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      rewrite H4, Hv65, Hv69, Hv73, Hv79, Hv85; simpl.
      unfold count_upper_even_upto in H10.
      rewrite <- H10; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Heven_false : Z.eqb (Z.rem i 2) 0 = false).
      { apply Z.eqb_neq. exact H. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
      rewrite Hnat; simpl.
      rewrite Z2Nat.id by lia.
      unfold is_even_index.
      rewrite Heven_false; simpl.
      unfold count_upper_even_upto in H5.
      rewrite <- H5; lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  prop_apply_p (CharArray.full_Zlength s_pre (len + 1) (l ++ 0 :: nil)).
  split_pure_spatial.
  - Intros_p Hlenapp.
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. auto.
    + Intros_p Hlenapp.
      dump_pre_spatial.
      assert (Hlen : Zlength l = len) by
        (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlenapp; simpl in Hlenapp; lia).
      assert (Hfrom_app_single :
        forall start xs x,
          count_upper_even_from start (xs ++ x :: nil) =
          count_upper_even_from start xs +
          (if andb (is_even_index (start + Zlength xs)) (is_upper_vowel x) then 1 else 0)).
      { intros start xs.
        revert start.
        induction xs as [| a xs IHxs]; intros start x.
        - simpl.
          rewrite Zlength_nil.
          replace (start + 0) with start by lia.
          destruct (andb (is_even_index start) (is_upper_vowel x)); reflexivity.
        - simpl.
          rewrite IHxs.
          rewrite Zlength_cons.
          replace (start + 1 + Zlength xs) with (start + Zlength (a :: xs)) by
            (rewrite Zlength_cons; lia).
          replace (start + Z.succ (Zlength xs)) with (start + Zlength (a :: xs)) by
            (rewrite Zlength_cons; lia).
          destruct (andb (is_even_index start) (is_upper_vowel a));
            destruct (andb (is_even_index (start + (Zlength xs + 1))) (is_upper_vowel x));
            lia. }
      assert (Hupto_ext :
        forall n l1 l2,
          (forall k, 0 <= k < Z.of_nat n -> Znth k l1 0 = Znth k l2 0) ->
          count_upper_even_upto_nat n l1 = count_upper_even_upto_nat n l2).
      { induction n as [| n IHn]; intros l1 l2 Heq.
        - reflexivity.
        - simpl.
          rewrite (IHn l1 l2).
          + rewrite Heq by lia.
            reflexivity.
          + intros k Hk. apply Heq. lia. }
      assert (Hbridge :
        forall xs, count_upper_even_upto (Zlength xs) xs = count_upper_even_from 0 xs).
      { apply rev_ind.
        - reflexivity.
        - intros x xs IHxs.
          unfold count_upper_even_upto.
          rewrite Zlength_app, Zlength_cons, Zlength_nil.
          simpl.
          replace (Zlength xs + (1 + 0)) with (Zlength xs + 1) by lia.
          assert (Hnat : Z.to_nat (Zlength xs + 1) = S (Z.to_nat (Zlength xs))) by
            (pose proof (Zlength_nonneg xs); lia).
          rewrite Hnat.
          simpl.
          rewrite Hupto_ext with (l2 := xs).
          + unfold count_upper_even_upto in IHxs.
            rewrite IHxs.
            unfold count_upper_even_upto.
            rewrite Z2Nat.id by apply Zlength_nonneg.
            rewrite Hfrom_app_single.
            rewrite app_Znth2.
            * replace (Zlength xs - Zlength xs) with 0 by lia.
              simpl.
              assert (HZnth_single : Znth 0 (x :: nil) 0 = x) by reflexivity.
              rewrite HZnth_single.
              destruct (andb (is_even_index (Zlength xs)) (is_upper_vowel x)); lia.
            * lia.
          + intros k Hk.
            apply app_Znth1.
            rewrite Z2Nat.id in Hk by apply Zlength_nonneg.
            lia. }
      unfold problem_98_spec.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite H4.
      rewrite <- Hlen.
      apply Hbridge.
Qed.
