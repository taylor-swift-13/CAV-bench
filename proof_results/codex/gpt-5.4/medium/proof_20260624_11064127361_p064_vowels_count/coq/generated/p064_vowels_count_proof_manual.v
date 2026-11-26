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
From SimpleC.EE.CAV.proof_20260624_11064127361_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  match goal with
  | H : retval = len |- _ => subst retval
  end.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
    cancel ((( &( "n" ) )) # Int |-> len).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold count_regular_vowels_upto.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 85).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 85 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 85 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 73).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 73 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 73 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 65).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 65 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 65 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 111).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 111 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 111 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 101).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 101 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 101 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 97).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 97 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 97 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 105).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 105 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 105 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 117).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 117 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 117 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 69).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 69 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 69 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = 79).
    {
      match goal with
      | Hch : Znth i (app l (0 :: nil)) 0 = 79 |- _ =>
          unfold Znth in Hch; rewrite app_nth1 in Hch by exact HiNat; exact Hch
      end.
    }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ 79 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      now rewrite Hnth.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    unfold is_regular_vowel.
    vm_compute.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hcnt : count = count_regular_vowels_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_regular_vowels_upto.
    assert (HiNat : (Z.to_nat i < length l)%nat).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      match goal with
      | Hlt : i < len, Hlen : Zlength l = len |- _ => rewrite Hlen; exact Hlt
      end.
    }
    assert (Hnth : nth (Z.to_nat i) l 0 = Znth i (app l (0 :: nil)) 0).
    { unfold Znth. rewrite app_nth1 by exact HiNat. reflexivity. }
    assert (Hdecomp : l = firstn (Z.to_nat i) l ++ nth (Z.to_nat i) l 0 :: skipn (S (Z.to_nat i)) l).
    {
      symmetry.
      apply firstn_skipn_middle.
      rewrite (nth_error_nth' l 0 HiNat).
      reflexivity.
    }
    rewrite Hdecomp at 2.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (length (firstn (Z.to_nat i) l) + 1)%nat.
    2: {
      assert (Hflen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
      { apply firstn_length_le. exact (Nat.lt_le_incl _ _ HiNat). }
      rewrite Hflen. simpl. reflexivity.
    }
    rewrite firstn_app_2.
    simpl.
    assert (Happ : forall p x, count_regular_vowels_list (p ++ x :: nil) = count_regular_vowels_list p + (if is_regular_vowel x then 1 else 0)).
    {
      intros p x.
      induction p as [| a p IHp]; simpl; lia.
    }
    rewrite Happ.
    assert (Hvowel_false : is_regular_vowel (nth (Z.to_nat i) l 0) = false).
    {
      assert (Hneq97 : nth (Z.to_nat i) l 0 <> 97).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 97 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq101 : nth (Z.to_nat i) l 0 <> 101).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 101 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq105 : nth (Z.to_nat i) l 0 <> 105).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 105 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq111 : nth (Z.to_nat i) l 0 <> 111).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 111 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq117 : nth (Z.to_nat i) l 0 <> 117).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 117 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq65 : nth (Z.to_nat i) l 0 <> 65).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 65 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq69 : nth (Z.to_nat i) l 0 <> 69).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 69 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq73 : nth (Z.to_nat i) l 0 <> 73).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 73 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq79 : nth (Z.to_nat i) l 0 <> 79).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 79 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Hneq85 : nth (Z.to_nat i) l 0 <> 85).
      {
        intro Heq.
        match goal with
        | H : Znth i (app l (0 :: nil)) 0 <> 85 |- _ => apply H
        end.
        rewrite <- Hnth.
        exact Heq.
      }
      assert (Heqb97 : (nth (Z.to_nat i) l 0 =? 97)%Z = false).
      { apply Z.eqb_neq. exact Hneq97. }
      assert (Heqb101 : (nth (Z.to_nat i) l 0 =? 101)%Z = false).
      { apply Z.eqb_neq. exact Hneq101. }
      assert (Heqb105 : (nth (Z.to_nat i) l 0 =? 105)%Z = false).
      { apply Z.eqb_neq. exact Hneq105. }
      assert (Heqb111 : (nth (Z.to_nat i) l 0 =? 111)%Z = false).
      { apply Z.eqb_neq. exact Hneq111. }
      assert (Heqb117 : (nth (Z.to_nat i) l 0 =? 117)%Z = false).
      { apply Z.eqb_neq. exact Hneq117. }
      assert (Heqb65 : (nth (Z.to_nat i) l 0 =? 65)%Z = false).
      { apply Z.eqb_neq. exact Hneq65. }
      assert (Heqb69 : (nth (Z.to_nat i) l 0 =? 69)%Z = false).
      { apply Z.eqb_neq. exact Hneq69. }
      assert (Heqb73 : (nth (Z.to_nat i) l 0 =? 73)%Z = false).
      { apply Z.eqb_neq. exact Hneq73. }
      assert (Heqb79 : (nth (Z.to_nat i) l 0 =? 79)%Z = false).
      { apply Z.eqb_neq. exact Hneq79. }
      assert (Heqb85 : (nth (Z.to_nat i) l 0 =? 85)%Z = false).
      { apply Z.eqb_neq. exact Hneq85. }
      unfold is_regular_vowel.
      rewrite Heqb97, Heqb101, Heqb105, Heqb111, Heqb117.
      rewrite Heqb65, Heqb69, Heqb73, Heqb79, Heqb85.
      reflexivity.
    }
    rewrite Hvowel_false.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_64_spec.
      assert (i = len) by lia.
      subst i.
      match goal with
      | Hcnt : count = count_regular_vowels_upto len l |- _ => rewrite Hcnt
      end.
      unfold count_regular_vowels_upto.
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite <- Hlen
      end.
      rewrite Zlength_correct.
      rewrite firstn_all2 by lia.
      assert (Hlast_l : Znth (len - 1) l 0 = 121).
      {
        match goal with
        | Hlast : Znth (len - 1) (app l (0 :: nil)) 0 = 121,
          Hlen : Zlength l = len |- _ =>
            rewrite <- Hlast;
            rewrite app_Znth1 by (rewrite Hlen; lia);
            reflexivity
        end.
      }
      assert (Hlast_add : last_y_add l = 1).
      {
        unfold last_y_add.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen
        end.
        assert (Heqb_len0 : (len =? 0)%Z = false).
        { apply Z.eqb_neq. lia. }
        rewrite Heqb_len0.
        rewrite Hlast_l.
        unfold is_y.
        vm_compute.
        reflexivity.
      }
      rewrite Hlast_add.
      lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_64_spec.
      assert (i = len) by lia.
      subst i.
      match goal with
      | Hcnt : count = count_regular_vowels_upto len l |- _ => rewrite Hcnt
      end.
      unfold count_regular_vowels_upto.
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite <- Hlen
      end.
      rewrite Zlength_correct.
      rewrite firstn_all2 by lia.
      assert (Hlast_l : Znth (len - 1) l 0 = 89).
      {
        match goal with
        | Hlast : Znth (len - 1) (app l (0 :: nil)) 0 = 89,
          Hlen : Zlength l = len |- _ =>
            rewrite <- Hlast;
            rewrite app_Znth1 by (rewrite Hlen; lia);
            reflexivity
        end.
      }
      assert (Hlast_add : last_y_add l = 1).
      {
        unfold last_y_add.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen
        end.
        assert (Heqb_len0 : (len =? 0)%Z = false).
        { apply Z.eqb_neq. lia. }
        rewrite Heqb_len0.
        rewrite Hlast_l.
        unfold is_y.
        vm_compute.
        reflexivity.
      }
      rewrite Hlast_add.
      lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      assert (len = 0) by lia.
      subst len.
      assert (i = 0) by lia.
      subst i.
      assert (l = nil).
      {
        rewrite Zlength_correct in *.
        destruct l as [| a l']; simpl in *.
        - reflexivity.
        - lia.
      }
      subst l.
      unfold problem_64_spec, last_y_add, count_regular_vowels_upto.
      simpl.
      lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (0 :: nil))).
  - split_pures.
    + dump_pre_spatial.
      match goal with
      | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz
      end.
    + dump_pre_spatial.
      unfold problem_64_spec.
      assert (i = len) by lia.
      subst i.
      match goal with
      | Hcnt : count = count_regular_vowels_upto len l |- _ => rewrite Hcnt
      end.
      unfold count_regular_vowels_upto.
      match goal with
      | Hlen : Zlength l = len |- _ => rewrite <- Hlen
      end.
      rewrite Zlength_correct.
      rewrite firstn_all2 by lia.
      assert (Hnot121 : Znth (len - 1) l 0 <> 121).
      {
        intro HC.
        match goal with
        | Hlast : Znth (len - 1) (app l (0 :: nil)) 0 <> 121,
          Hlen : Zlength l = len |- _ =>
            apply Hlast;
            rewrite app_Znth1 by (rewrite Hlen; lia);
            exact HC
        end.
      }
      assert (Hnot89 : Znth (len - 1) l 0 <> 89).
      {
        intro HC.
        match goal with
        | Hlast : Znth (len - 1) (app l (0 :: nil)) 0 <> 89,
          Hlen : Zlength l = len |- _ =>
            apply Hlast;
            rewrite app_Znth1 by (rewrite Hlen; lia);
            exact HC
        end.
      }
      assert (Hnoty : is_y (Znth (len - 1) l 0) = false).
      {
        assert (Heqb121 : (Znth (len - 1) l 0 =? 121)%Z = false).
        { apply Z.eqb_neq. exact Hnot121. }
        assert (Heqb89 : (Znth (len - 1) l 0 =? 89)%Z = false).
        { apply Z.eqb_neq. exact Hnot89. }
        unfold is_y.
        rewrite Heqb121, Heqb89.
        reflexivity.
      }
      assert (Hlast_add : last_y_add l = 0).
      {
        unfold last_y_add.
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite Hlen
        end.
        assert (Heqb_len0 : (len =? 0)%Z = false).
        { apply Z.eqb_neq. lia. }
        rewrite Heqb_len0.
        rewrite Hnoty.
        reflexivity.
      }
      rewrite Hlast_add.
      lia.
Qed.
