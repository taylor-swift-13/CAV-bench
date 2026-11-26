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
From SimpleC.EE.CAV.verify_20260627_16235410983_p098_count_upper Require Import p098_count_upper_goal.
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
  - rewrite H.
    cancel (((&( "n" ))) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold count_upper_even_upto.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index, is_upper_vowel.
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod
    end.
    rewrite app_Znth1 in H, H0, H1, H2, H3 by lia.
    repeat
      match goal with
      | Hneq : ?x <> ?c |- context[Z.eqb ?x ?c] =>
          rewrite (proj2 (Z.eqb_neq x c) Hneq)
      end.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    unfold count_upper_even_upto.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold is_even_index.
    assert (Heven_false: Z.eqb (Z.rem i 2) 0 = false).
    { apply Z.eqb_neq.
      lia. }
    rewrite Heven_false.
    reflexivity.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_98_spec.
    match goal with
    | Hc : count = count_upper_even_upto i l |- _ => rewrite Hc
    end.
    replace i with (Zlength l) by lia.
    assert (Hstep: forall (j: Z) (xs: list Z),
      0 <= j ->
      count_upper_even_upto (j + 1) xs =
        count_upper_even_upto j xs +
        (if andb (is_even_index j) (is_upper_vowel (Znth j xs 0))
         then 1 else 0)).
    { intros j xs Hj.
      unfold count_upper_even_upto.
      replace (j + 1) with (Z.succ j) by lia.
      rewrite Z2Nat.inj_succ by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat j)) with j by lia.
      destruct (is_even_index j && is_upper_vowel (Znth j xs 0))%bool; lia. }
    assert (Hgen: forall (prefix suffix: list Z),
      count_upper_even_upto (Zlength (prefix ++ suffix)) (prefix ++ suffix) =
      count_upper_even_upto (Zlength prefix) (prefix ++ suffix) +
      count_upper_even_from (Zlength prefix) suffix).
    { intros prefix suffix.
      revert prefix.
      induction suffix as [| x xs IH]; intros prefix.
      - rewrite app_nil_r.
        simpl.
        lia.
      - replace (prefix ++ x :: xs) with ((prefix ++ x :: nil) ++ xs) by
          (rewrite <- app_assoc; reflexivity).
        rewrite IH.
        replace (Zlength (prefix ++ x :: nil)) with (Zlength prefix + 1) by
          (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        rewrite Hstep by (pose proof (Zlength_nonneg prefix); lia).
        replace (Znth (Zlength prefix) ((prefix ++ x :: nil) ++ xs) 0) with x.
        + simpl.
          lia.
        + rewrite <- app_assoc.
          simpl.
          rewrite app_Znth2 by lia.
          rewrite Zminus_diag.
          reflexivity. }
    specialize (Hgen nil l).
    simpl in Hgen.
    rewrite Hgen.
    rewrite Zlength_nil.
    reflexivity.
Qed.
