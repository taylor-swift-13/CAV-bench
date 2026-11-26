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
From SimpleC.EE.CAV.verify_20260613_14250829725_p122_add_elements Require Import p122_add_elements_goal.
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
  lazymatch goal with
  | Hrange : sum_two_digit_int_range ?k ?xs |- _ =>
      unfold sum_two_digit_int_range in Hrange;
      let Hi0 := fresh "Hi0" in
      let Hik := fresh "Hik" in
      let Hadd := fresh "Hadd" in
      assert (Hi0 : 0 <= i) by lia;
      assert (Hik : i < k) by lia;
      pose proof (Hrange i Hi0 Hik) as Hadd;
      destruct Hadd as [_ Hadd];
      lazymatch goal with
      | Heq : s = sum_two_digit_upto i xs |- _ => rewrite <- Heq in Hadd
      end
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures;
      try (dump_pre_spatial; try assumption; try lia).
    lazymatch goal with
    | Heq : s = sum_two_digit_upto i lv |- _ => rewrite Heq
    end.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; reflexivity).
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlow.
    + destruct (Z.leb (Znth i lv 0) 99) eqn:Hhigh.
      * reflexivity.
      * apply Z.leb_gt in Hhigh. lia.
    + apply Z.leb_gt in Hlow. lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures;
      try (dump_pre_spatial; try assumption; try lia).
    lazymatch goal with
    | Heq : s = sum_two_digit_upto i lv |- _ => rewrite Heq
    end.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; reflexivity).
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlow.
    + apply Z.leb_le in Hlow. lia.
    + reflexivity.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - repeat split_pures;
      try (dump_pre_spatial; try assumption; try lia).
    lazymatch goal with
    | Heq : s = sum_two_digit_upto i lv |- _ => rewrite Heq
    end.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; reflexivity).
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlow.
    + destruct (Z.leb (Znth i lv 0) 99) eqn:Hhigh.
      * apply Z.leb_le in Hhigh. lia.
      * reflexivity.
    + apply Z.leb_gt in Hlow. lia.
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
    lazymatch goal with
    | Heq : s = sum_two_digit_upto k_pre lv |- _ => rewrite Heq
    end.
    unfold sum_two_digit_upto.
    assert (Hk_bounds : 0 <= k_pre <= Zlength lv) by lia.
    assert (Hprefix_nat :
      forall n,
        Z.of_nat n <= Zlength lv ->
        sum_two_digit_upto_nat n lv =
        fold_left Z.add
          (filter (fun z => ((-99 <=? z) && (z <=? 99))%bool)
             (sublist 0 (Z.of_nat n) lv)) 0).
    {
      intros n.
      induction n as [| n IH]; intro Hn.
      - simpl. reflexivity.
      - simpl.
        rewrite IH by lia.
        replace (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat n + 1) by lia.
        rewrite (sublist_split 0 (Z.of_nat n + 1) (Z.of_nat n) lv) by lia.
        rewrite (sublist_single 0 (Z.of_nat n) lv) by lia.
        rewrite filter_app.
        rewrite fold_left_app.
        simpl.
        destruct
          (((-99 <=? Znth (Z.of_nat n) lv 0) &&
            (Znth (Z.of_nat n) lv 0 <=? 99))%bool);
          simpl; reflexivity.
    }
    assert (Hbool :
      forall a,
        is_at_most_two_digits a =
        ((-99 <=? a) && (a <=? 99))%bool).
    {
      intro a.
      unfold is_at_most_two_digits.
      destruct (((-100 <? a) && (a <? 100))%bool) eqn:Hlt;
      destruct (((-99 <=? a) && (a <=? 99))%bool) eqn:Hle;
      try reflexivity.
      - apply andb_true_iff in Hlt as [Hlt1 Hlt2].
        apply Z.ltb_lt in Hlt1.
        apply Z.ltb_lt in Hlt2.
        apply andb_false_iff in Hle as [Hle1 | Hle2].
        + apply Z.leb_gt in Hle1. lia.
        + apply Z.leb_gt in Hle2. lia.
      - apply andb_false_iff in Hlt as [Hlt1 | Hlt2].
        + apply Z.ltb_ge in Hlt1.
          apply andb_true_iff in Hle as [Hle1 Hle2].
          apply Z.leb_le in Hle1.
          apply Z.leb_le in Hle2.
          lia.
        + apply Z.ltb_ge in Hlt2.
          apply andb_true_iff in Hle as [Hle1 Hle2].
          apply Z.leb_le in Hle1.
          apply Z.leb_le in Hle2.
          lia.
    }
    assert (Hfilter_eq :
      filter is_at_most_two_digits (sublist 0 k_pre lv) =
      filter (fun z => ((-99 <=? z) && (z <=? 99))%bool)
        (sublist 0 k_pre lv)).
    {
      induction (sublist 0 k_pre lv) as [| a tl IH]; simpl.
      - reflexivity.
      - rewrite Hbool, IH. reflexivity.
    }
    rewrite (Hprefix_nat (Z.to_nat k_pre)) by (rewrite Z2Nat.id by lia; lia).
    rewrite Z2Nat.id by lia.
    rewrite <- Hfilter_eq.
    reflexivity.
Qed.
