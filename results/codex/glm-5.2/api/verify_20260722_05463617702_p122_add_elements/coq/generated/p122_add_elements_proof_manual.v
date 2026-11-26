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
From SimpleC.EE.CAV.verify_20260722_05463617702_p122_add_elements Require Import p122_add_elements_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p122_add_elements.
Local Open Scope sac.

Lemma proof_of_p122_add_elements_safety_wit_6 : p122_add_elements_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - specialize (H10 i H7 H1) as [_ Hsr].
    rewrite <- H11 in Hsr.
    lia.
  - specialize (H10 i H7 H1) as [_ Hsr].
    rewrite <- H11 in Hsr.
    lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep : sum_two_digit_upto (i + 1) lv = sum_two_digit_upto i lv + Znth i lv 0).
    { unfold sum_two_digit_upto.
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite Z2Nat.inj_succ by lia.
      cbn [sum_two_digit_upto_nat].
      rewrite Z2Nat.id by lia.
      assert (Hb1 : Z.leb (-99) (Znth i lv 0) = true) by (apply Z.leb_le; lia).
      assert (Hb2 : Z.leb (Znth i lv 0) 99 = true) by (apply Z.leb_le; lia).
      rewrite Hb1, Hb2.
      simpl.
      reflexivity. }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep : sum_two_digit_upto (i + 1) lv = sum_two_digit_upto i lv).
    { unfold sum_two_digit_upto.
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite Z2Nat.inj_succ by lia.
      cbn [sum_two_digit_upto_nat].
      rewrite Z2Nat.id by lia.
      assert (Hb1 : Z.leb (-99) (Znth i lv 0) = false).
      { destruct (Z.leb (-99) (Znth i lv 0)) eqn:E.
        - apply Z.leb_le in E. lia.
        - reflexivity. }
      rewrite Hb1.
      simpl.
      reflexivity. }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep : sum_two_digit_upto (i + 1) lv = sum_two_digit_upto i lv).
    { unfold sum_two_digit_upto.
      replace (i + 1) with (Z.succ i) by reflexivity.
      rewrite Z2Nat.inj_succ by lia.
      cbn [sum_two_digit_upto_nat].
      rewrite Z2Nat.id by lia.
      assert (Hb2 : Z.leb (Znth i lv 0) 99 = false).
      { destruct (Z.leb (Znth i lv 0) 99) eqn:E.
        - apply Z.leb_le in E. lia.
        - reflexivity. }
      rewrite Hb2.
      destruct (Z.leb (-99) (Znth i lv 0)); simpl; reflexivity. }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    assert (Hi : i = k_pre) by lia.
    subst i.
    unfold problem_122_spec.
    simpl.
    rewrite H9.
    unfold sum_two_digit_upto.
    assert (Hkid : Z.of_nat (Z.to_nat k_pre) = k_pre) by (apply Z2Nat.id; lia).
    assert (Hequiv : forall x, is_at_most_two_digits x = andb (Z.leb (-99) x) (Z.leb x 99)).
    { intro x. unfold is_at_most_two_digits.
      assert (Heq1 : Z.ltb (-100) x = Z.leb (-99) x).
      { destruct (Z.ltb (-100) x) eqn:E1; destruct (Z.leb (-99) x) eqn:E2; simpl; try reflexivity; lia. }
      assert (Heq2 : Z.ltb x 100 = Z.leb x 99).
      { destruct (Z.ltb x 100) eqn:E1; destruct (Z.leb x 99) eqn:E2; simpl; try reflexivity; lia. }
      rewrite Heq1, Heq2. reflexivity. }
    assert (Hmain : forall n, Z.of_nat n <= Zlength lv ->
      sum_two_digit_upto_nat n lv =
      fold_left Z.add (filter is_at_most_two_digits (sublist 0 (Z.of_nat n) lv)) 0).
    { intro n. induction n.
      - intro. simpl. reflexivity.
      - intro Hbound.
        cbn [sum_two_digit_upto_nat].
        assert (HnS : Z.of_nat (S n) = Z.of_nat n + 1) by (rewrite Nat2Z.inj_succ; reflexivity).
        rewrite HnS.
        rewrite (sublist_split 0 (Z.of_nat n + 1) (Z.of_nat n) lv) by lia.
        rewrite (sublist_single 0 (Z.of_nat n) lv) by lia.
        rewrite filter_app.
        rewrite fold_left_app.
        assert (Hbound' : Z.of_nat n <= Zlength lv) by lia.
        rewrite (IHn Hbound').
        simpl.
        rewrite Hequiv.
        destruct (andb (Z.leb (-99) (Znth (Z.of_nat n) lv 0)) (Z.leb (Znth (Z.of_nat n) lv 0) 99)) eqn:Hcond; simpl; lia. }
    rewrite Hmain.
    2: { rewrite Hkid. lia. }
    rewrite Hkid.
    reflexivity.
Qed.
