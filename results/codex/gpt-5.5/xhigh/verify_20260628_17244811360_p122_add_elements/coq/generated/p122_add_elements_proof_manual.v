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
From SimpleC.EE.CAV.verify_20260628_17244811360_p122_add_elements Require Import p122_add_elements_goal.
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
  specialize (H8 i H9 H1) as [_ Hsum].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_1 : p122_add_elements_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_1 : p122_add_elements_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hstep : sum_two_digit_upto (i + 1) lv =
                  sum_two_digit_upto i lv + Znth i lv 0).
  { unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlow;
    destruct (Z.leb (Znth i lv 0) 99) eqn:Hhigh; simpl.
    - reflexivity.
    - apply Z.leb_gt in Hhigh. lia.
    - apply Z.leb_gt in Hlow. lia.
    - apply Z.leb_gt in Hlow. lia. }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hstep : sum_two_digit_upto (i + 1) lv = sum_two_digit_upto i lv).
  { unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (Z.leb (-99) (Znth i lv 0)) eqn:Hlow; simpl.
    - apply Z.leb_le in Hlow. lia.
    - reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hstep : sum_two_digit_upto (i + 1) lv = sum_two_digit_upto i lv).
  { unfold sum_two_digit_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    destruct (Z.leb (Znth i lv 0) 99) eqn:Hhigh.
    - apply Z.leb_le in Hhigh. lia.
    - destruct (Z.leb (-99) (Znth i lv 0)); reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = k_pre) by lia.
  subst i.
  assert (Hbridge : forall (lv : list Z) (k : Z),
    0 <= k <= Zlength lv ->
    sum_two_digit_upto k lv =
    fold_left Z.add (filter is_at_most_two_digits (sublist 0 k lv)) 0).
  { intros lv0 k Hk.
    remember (Z.to_nat k) as n eqn:Hn.
    assert (Hk_eq : k = Z.of_nat n) by (subst n; lia).
    subst k.
    clear Hn.
    revert lv0 Hk.
    induction n as [| n IH]; intros lv0 Hk.
    - unfold sum_two_digit_upto.
      simpl.
      unfold sublist.
      simpl.
      reflexivity.
    - specialize (IH lv0 ltac:(lia)).
      unfold sum_two_digit_upto in IH.
      replace (Z.to_nat (Z.of_nat n)) with n in IH by lia.
      unfold sum_two_digit_upto at 1.
      replace (Z.to_nat (Z.of_nat (S n))) with (S n) by lia.
      simpl.
      change (Z.pos (Pos.of_succ_nat n)) with (Z.of_nat (S n)).
      rewrite (sublist_split 0 (Z.of_nat (S n)) (Z.of_nat n) lv0) by lia.
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite (sublist_single 0 (Z.of_nat n) lv0) by lia.
      rewrite filter_app.
      rewrite fold_left_app.
      simpl.
      rewrite IH.
      unfold is_at_most_two_digits.
      assert (Hbool :
        ((-99 <=? Znth (Z.of_nat n) lv0 0) &&
         (Znth (Z.of_nat n) lv0 0 <=? 99))%bool =
        ((-100 <? Znth (Z.of_nat n) lv0 0) &&
         (Znth (Z.of_nat n) lv0 0 <? 100))%bool).
      { apply eq_true_iff_eq.
        rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt.
        lia. }
      rewrite Hbool.
      destruct (((-100 <? Znth (Z.of_nat n) lv0 0) &&
                 (Znth (Z.of_nat n) lv0 0 <? 100))%bool); reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - dump_pre_spatial.
    unfold problem_122_spec.
    rewrite H9.
    rewrite (Hbridge lv k_pre) by lia.
    reflexivity.
Qed.
