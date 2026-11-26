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
From SimpleC.EE.CAV.verify_20260626_1519361093_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_prime_hex_upto, count_prime_hex_list.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 68).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 55).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 51).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 50).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 53).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    assert (HZnth : Znth i l 0 = 66).
    { rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
      exact H. }
    rewrite Hcount_succ by lia.
    rewrite HZnth.
    unfold is_prime_hex.
    simpl.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hcount_succ : forall j xs, 0 <= j < Zlength xs ->
      count_prime_hex_upto (j + 1) xs =
      count_prime_hex_upto j xs + (if is_prime_hex (Znth j xs 0) then 1 else 0)).
    { intros j xs Hj.
      assert (Hcount_app : forall ys y,
        count_prime_hex_list (ys ++ y :: nil) =
        count_prime_hex_list ys + (if is_prime_hex y then 1 else 0)).
      { induction ys as [| a ys IH]; intros y; simpl.
        - lia.
        - rewrite IH.
          destruct (is_prime_hex a); destruct (is_prime_hex y); lia. }
      assert (Hfirst : firstn (Z.to_nat (j + 1)) xs =
                       firstn (Z.to_nat j) xs ++ Znth j xs 0 :: nil).
      { pose proof (sublist_one_ele' 0 (Z.to_nat j) xs) as Hsub.
        specialize (Hsub ltac:(rewrite Zlength_correct in Hj; lia)).
        unfold Nsublist in Hsub.
        simpl in Hsub.
        replace (Z.to_nat j + 1)%nat with (Z.to_nat (j + 1)) in Hsub by lia.
        replace (nth (Z.to_nat j) xs 0) with (Znth j xs 0) in Hsub by
          (unfold Znth; reflexivity).
        exact Hsub. }
      unfold count_prime_hex_upto.
      rewrite Hfirst.
      rewrite Hcount_app.
      reflexivity. }
    rewrite Hcount_succ by lia.
    rewrite <- (app_Znth1 0 l (0 :: nil) i) by lia.
    unfold is_prime_hex.
    repeat match goal with
    | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y); [lia | simpl]
    end.
    lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_3 : p078_hex_key_entail_wit_3.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full num_pre (len + 1) (l ++ 0 :: nil)).
    cancel ((( &( "i" ) )) # Int  |-> len).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_78_spec.
    match goal with
    | Hout : out = count_prime_hex_upto len l |- _ => rewrite Hout
    end.
    unfold count_prime_hex_upto.
    replace (Z.to_nat len) with (length l) by
      (match goal with
       | Hlen : Zlength l = len |- _ => rewrite <- Hlen; rewrite Zlength_correct; lia
       end).
    rewrite firstn_all.
    reflexivity.
Qed.
