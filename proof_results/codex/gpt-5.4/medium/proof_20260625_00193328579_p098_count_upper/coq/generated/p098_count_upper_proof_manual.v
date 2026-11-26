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
From SimpleC.EE.CAV.proof_20260625_00193328579_p098_count_upper Require Import p098_count_upper_goal.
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
  split_pure_spatial.
  - subst retval.
    entailer!.
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hch : Znth i l 0 = 85 |- _ => rewrite Hch
    end.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hch : Znth i l 0 = 73 |- _ => rewrite Hch
    end.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_refl.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hch : Znth i l 0 = 65 |- _ => rewrite Hch
    end.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hch : Znth i l 0 = 69 |- _ => rewrite Hch
    end.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_refl.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hch : Znth i l 0 = 79 |- _ => rewrite Hch
    end.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_refl.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    match goal with
    | Hzlen : Zlength l = len |- _ => rewrite app_Znth1 in * by (rewrite Hzlen; lia)
    end.
    assert (Hznth : Znth i l 0 <> 65 /\ Znth i l 0 <> 69 /\ Znth i l 0 <> 73 /\ Znth i l 0 <> 79 /\ Znth i l 0 <> 85).
    {
      repeat split; intro HC; congruence
    }
    destruct Hznth as [H65 [H69 [H73 [H79 H85]]]].
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Heven : ?r = 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = true) by (apply Z.eqb_eq; exact Heven);
        rewrite Heqb; clear Heqb
    end.
    rewrite Z.eqb_neq by exact H65.
    rewrite Z.eqb_neq by exact H69.
    rewrite Z.eqb_neq by exact H73.
    rewrite Z.eqb_neq by exact H79.
    rewrite Z.eqb_neq by exact H85.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    all: try (dump_pre_spatial; auto; lia).
    match goal with
    | Hcnt : count = count_upper_even_upto i l |- _ => rewrite Hcnt
    end.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite Z2Nat.id by lia.
    unfold is_even_index.
    match goal with
    | Hodd : ?r <> 0 |- _ =>
        assert (Heqb : Z.eqb r 0 = false) by (apply Z.eqb_neq; exact Hodd);
        rewrite Heqb; clear Heqb
    end.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold problem_98_spec.
      assert (Hi : i = len) by lia.
      subst i.
      match goal with
      | Hcnt : count = count_upper_even_upto len l |- _ => rewrite Hcnt
      end.
      assert (Hfinal : count_upper_even_upto len l = count_upper_even_from 0 l).
      {
        match goal with
        | Hlen : Zlength l = len |- _ => rewrite <- Hlen
        end.
        unfold count_upper_even_upto.
        rewrite Zlength_correct.
        replace (Z.to_nat (Z.of_nat (length l))) with (length l) by lia.
        clear.
        induction l using rev_ind.
        - reflexivity.
        - rewrite app_length.
          simpl.
          replace (length x + 1)%nat with (S (length x)) by lia.
          simpl count_upper_even_upto_nat.
          rewrite <- IHl.
          assert (Hznth : Znth (Z.of_nat (length x)) (x ++ a :: nil) 0 = a).
          {
            rewrite Znth_app2 by lia.
            replace (Z.of_nat (length x) - Zlength x) with 0 by (rewrite Zlength_correct; lia).
            reflexivity.
          }
          rewrite count_upper_even_from_app.
          simpl count_upper_even_from.
          rewrite Zlength_correct.
          rewrite Hznth.
          destruct (andb (is_even_index (Z.of_nat (length x))) (is_upper_vowel a)); lia.
      }
      exact Hfinal.
Qed.
