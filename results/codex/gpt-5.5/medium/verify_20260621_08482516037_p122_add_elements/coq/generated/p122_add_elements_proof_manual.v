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
From SimpleC.EE.CAV.verify_20260621_08482516037_p122_add_elements Require Import p122_add_elements_goal.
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
  pose proof (H8 i ltac:(lia) ltac:(lia)) as [_ Hsum].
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
  pre_process; subst.
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full arr_pre (Zlength lv) lv)].
  all: dump_pre_spatial;
    try solve [
      eassumption
    | lia ].
  unfold sum_two_digit_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  destruct (Z.leb_spec (-99) (Znth i lv 0));
    destruct (Z.leb_spec (Znth i lv 0) 99);
    simpl;
    try reflexivity; lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_2 : p122_add_elements_entail_wit_2_2.
Proof.
  pre_process; subst.
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full arr_pre (Zlength lv) lv)].
  all: dump_pre_spatial;
    try solve [
      eassumption
    | lia ].
  unfold sum_two_digit_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  destruct (Z.leb_spec (-99) (Znth i lv 0));
    destruct (Z.leb_spec (Znth i lv 0) 99);
    simpl;
    try reflexivity; lia.
Qed.

Lemma proof_of_p122_add_elements_entail_wit_2_3 : p122_add_elements_entail_wit_2_3.
Proof.
  pre_process; subst.
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full arr_pre (Zlength lv) lv)].
  all: dump_pre_spatial;
    try solve [
      eassumption
    | lia ].
  unfold sum_two_digit_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  destruct (Z.leb_spec (-99) (Znth i lv 0));
    destruct (Z.leb_spec (Znth i lv 0) 99);
    simpl;
    try reflexivity; lia.
Qed.

Lemma proof_of_p122_add_elements_return_wit_1 : p122_add_elements_return_wit_1.
Proof.
  pre_process; subst.
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full arr_pre (Zlength lv) lv)].
  all: dump_pre_spatial;
    try solve [
      eassumption
    | lia ].
  assert (Hspec : forall arr k result,
    0 <= k ->
    k <= Zlength arr ->
    result = sum_two_digit_upto k arr ->
    problem_122_spec arr k result).
  {
    intros arr k result Hk Hklen Hres.
    subst result.
    unfold problem_122_spec.
    assert (Hnat : exists n, k = Z.of_nat n).
    { exists (Z.to_nat k). lia. }
    destruct Hnat as [n Hn].
    subst k.
    unfold sum_two_digit_upto.
    replace (Z.to_nat (Z.of_nat n)) with n by lia.
    revert arr Hklen.
    induction n as [| n IH]; intros arr Hklen.
    - simpl.
      unfold sublist.
      simpl.
      reflexivity.
    - rewrite (sublist_split 0 (Z.of_nat (S n)) (Z.of_nat n) arr) by lia.
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite (sublist_single 0 (Z.of_nat n) arr) by lia.
      rewrite filter_app.
      simpl.
      rewrite fold_left_app.
      simpl.
      rewrite IH by lia.
      replace (Z.of_nat (Z.to_nat (Z.of_nat n))) with (Z.of_nat n) by lia.
      unfold is_at_most_two_digits.
      set (x := Znth (Z.of_nat n) arr 0).
      destruct (Z.leb_spec (-99) x);
        destruct (Z.leb_spec x 99);
        destruct (Z.ltb_spec (-100) x);
        destruct (Z.ltb_spec x 100);
        simpl; try lia; reflexivity.
  }
  assert (i = k_pre) by lia.
  subst i.
  apply Hspec; try lia; reflexivity.
Qed.
