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
From SimpleC.EE.CAV.verify_20260722_02145616351_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlt : 2 * i + 1 < Zlength lv) by lia.
    assert (Hrange := H5 i H6 Hlt).
    destruct Hrange as [[_ _] [Hlo Hhi]].
    rewrite H8.
    replace (Znth (i * 2 + 1) lv 0) with (Znth (2 * i + 1) lv 0) by (f_equal; lia).
    exact Hhi.
  - dump_pre_spatial.
    assert (Hlt : 2 * i + 1 < Zlength lv) by lia.
    assert (Hrange := H5 i H6 Hlt).
    destruct Hrange as [[_ _] [Hlo Hhi]].
    rewrite H8.
    replace (Znth (i * 2 + 1) lv 0) with (Znth (2 * i + 1) lv 0) by (f_equal; lia).
    exact Hlo.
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
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sum_even_at_odd_upto in *.
      assert (Hzt : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
      rewrite Hzt.
      assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
      change (sum_even_at_odd_upto_nat (S (Z.to_nat i)) lv) with
        (if Z.eqb (Z.rem (Znth (2 * Z.of_nat (Z.to_nat i) + 1) lv 0) 2) 0
         then sum_even_at_odd_upto_nat (Z.to_nat i) lv + Znth (2 * Z.of_nat (Z.to_nat i) + 1) lv 0
         else sum_even_at_odd_upto_nat (Z.to_nat i) lv)%Z.
      rewrite Hzi.
      replace (Znth (2 * i + 1) lv 0) with (Znth (i * 2 + 1) lv 0) by (f_equal; lia).
      rewrite H.
      simpl.
      rewrite <- H8.
      reflexivity.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sum_even_at_odd_upto in *.
      assert (Hzt : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
      rewrite Hzt.
      assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
      change (sum_even_at_odd_upto_nat (S (Z.to_nat i)) lv) with
        (if Z.eqb (Z.rem (Znth (2 * Z.of_nat (Z.to_nat i) + 1) lv 0) 2) 0
         then sum_even_at_odd_upto_nat (Z.to_nat i) lv + Znth (2 * Z.of_nat (Z.to_nat i) + 1) lv 0
         else sum_even_at_odd_upto_nat (Z.to_nat i) lv)%Z.
      rewrite Hzi.
      replace (Znth (2 * i + 1) lv 0) with (Znth (i * 2 + 1) lv 0) by (f_equal; lia).
      destruct (Z.eqb (Z.rem (Znth (i * 2 + 1) lv 0) 2) 0) eqn:Heqb.
      * exfalso.
        apply Z.eqb_eq in Heqb.
        apply H. exact Heqb.
      * simpl.
        rewrite <- H8.
        reflexivity.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    assert (Hmod : 0 <= Zlength lv mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    assert (Hdvd : Zlength lv = 2 * (Zlength lv / 2) + Zlength lv mod 2) by (apply Z.div_mod; lia).
    assert (Hi : Zlength lv / 2 = i) by lia.
    rewrite Hi.
    exact H7.
Qed.
