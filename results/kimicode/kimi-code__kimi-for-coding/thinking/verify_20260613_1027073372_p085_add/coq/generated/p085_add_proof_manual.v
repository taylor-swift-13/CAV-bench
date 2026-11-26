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
From SimpleC.EE.CAV.verify_20260613_1027073372_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  unfold add_int_range in H7.
  assert (Hrange : INT_MIN <= s + Znth (i * 2 + 1) lv 0 <= INT_MAX).
  {
    assert (Hi : 2 * i + 1 < Zlength lv) by (rewrite <- H3; lia).
    specialize (H7 i H4 Hi).
    destruct H7 as [_ H7].
    replace (s + Znth (i * 2 + 1) lv 0)
      with (sum_even_at_odd_upto i lv + Znth (2 * i + 1) lv 0).
    - exact H7.
    - rewrite H6.
      assert (Hidx : i * 2 + 1 = 2 * i + 1) by lia.
      rewrite Hidx.
      reflexivity.
  }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H6.
      assert (Hidx : i * 2 + 1 = 2 * i + 1) by lia.
      rewrite Hidx.
      unfold sum_even_at_odd_upto in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      rewrite Hidx in H.
      match goal with
      | |- context [if ?c then _ else _] => destruct c eqn:E
      end.
      * reflexivity.
      * exfalso. apply Z.eqb_neq in E. contradiction.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H6.
      assert (Hidx : i * 2 + 1 = 2 * i + 1) by lia.
      rewrite Hidx in H.
      unfold sum_even_at_odd_upto in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      match goal with
      | |- context [if ?c then _ else _] => destruct c eqn:E
      end.
      * exfalso. apply Z.eqb_eq in E. contradiction.
      * reflexivity.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    rewrite H5.
    assert (Hi : i = Zlength lv / 2).
    { apply Z.div_unique with (r := Zlength lv - 2 * i); lia. }
    rewrite Hi.
    reflexivity.
Qed.
