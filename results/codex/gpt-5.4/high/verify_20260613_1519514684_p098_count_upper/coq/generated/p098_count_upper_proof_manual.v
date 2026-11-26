Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_1519514684_p098_count_upper Require Import p098_count_upper_goal.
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
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold count_upper_even_upto.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      replace (Znth i l 0) with 85 by (symmetry; exact H).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      replace (Znth i l 0) with 73 by (symmetry; exact H).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      replace (Znth i l 0) with 65 by (symmetry; exact H).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      replace (Znth i l 0) with 69 by (symmetry; exact H).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      replace (Znth i l 0) with 79 by (symmetry; exact H).
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      assert (Hneq85 : Znth i l 0 <> 85).
      { intro Hz. apply H. rewrite app_Znth1 by (rewrite Hlen_l; lia). exact Hz. }
      assert (Hneq79 : Znth i l 0 <> 79).
      { intro Hz. apply H0. rewrite app_Znth1 by (rewrite Hlen_l; lia). exact Hz. }
      assert (Hneq73 : Znth i l 0 <> 73).
      { intro Hz. apply H1. rewrite app_Znth1 by (rewrite Hlen_l; lia). exact Hz. }
      assert (Hneq69 : Znth i l 0 <> 69).
      { intro Hz. apply H2. rewrite app_Znth1 by (rewrite Hlen_l; lia). exact Hz. }
      assert (Hneq65 : Znth i l 0 <> 65).
      { intro Hz. apply H3. rewrite app_Znth1 by (rewrite Hlen_l; lia). exact Hz. }
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index, is_upper_vowel.
      match goal with
      | Heven : _ % 2 = 0 |- _ =>
          assert (Hevenb : (i % 2 =? 0)%Z = true) by (apply Z.eqb_eq; exact Heven);
          rewrite Hevenb
      end.
      apply Z.eqb_neq in Hneq85.
      apply Z.eqb_neq in Hneq79.
      apply Z.eqb_neq in Hneq73.
      apply Z.eqb_neq in Hneq69.
      apply Z.eqb_neq in Hneq65.
      rewrite Hneq85, Hneq79, Hneq73, Hneq69, Hneq65.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      unfold count_upper_even_upto.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat. simpl.
      repeat rewrite Z2Nat.id by lia.
      unfold is_even_index.
      match goal with
      | Hodd : _ % 2 <> 0 |- _ =>
          assert (Hoddb : (i % 2 =? 0)%Z = false) by (apply Z.eqb_neq; exact Hodd);
          rewrite Hoddb
      end.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = len).
  {
    rewrite Zlength_app in Hlen.
    rewrite Zlength_cons in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      repeat match goal with
      | H : _ = _ |- _ => rewrite H in *
      end.
      unfold problem_98_spec.
      assert (Hfull : count_upper_even_upto len l = count_upper_even_from 0 l).
      {
        assert (Hfrom_snoc :
          forall (pref : list Z) (x start : Z),
            count_upper_even_from start (pref ++ x :: nil) =
            count_upper_even_from start pref +
            (if andb (is_even_index (start + Zlength pref)) (is_upper_vowel x)
             then 1 else 0)).
        {
          induction pref as [| a pref IH]; intros x start.
          - simpl.
            rewrite Zlength_nil.
            replace (start + 0) with start by lia.
            destruct (andb (is_even_index start) (is_upper_vowel x)); lia.
          - simpl.
            rewrite IH.
            replace (start + Zlength (a :: pref)) with ((start + 1) + Zlength pref).
            2: { rewrite Zlength_cons. simpl. lia. }
            lia.
        }
        assert (Hupto_sublist :
          forall n : nat,
            (n <= Z.to_nat len)%nat ->
            count_upper_even_upto_nat n l =
            count_upper_even_from 0 (sublist 0 (Z.of_nat n) l)).
        {
          induction n as [| n IH]; intros Hn.
          - reflexivity.
          - simpl count_upper_even_upto_nat.
            rewrite IH by lia.
            rewrite (sublist_split 0 (Z.of_nat (S n)) (Z.of_nat n) l) by lia.
            replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
            rewrite (sublist_single 0 (Z.of_nat n) l) by lia.
            simpl.
            rewrite Hfrom_snoc with (start := 0).
            replace (0 + Zlength (sublist 0 (Z.of_nat n) l)) with (Z.of_nat n).
            2: { rewrite Zlength_sublist by lia. lia. }
            destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l 0))); lia.
        }
        unfold count_upper_even_upto.
        rewrite Hupto_sublist by lia.
        rewrite Z2Nat.id by lia.
        unfold sublist.
        simpl.
        rewrite firstn_all2 by (rewrite <- Hlen_l; rewrite Zlength_correct; lia).
        reflexivity.
      }
      exact Hfull.
Qed.
