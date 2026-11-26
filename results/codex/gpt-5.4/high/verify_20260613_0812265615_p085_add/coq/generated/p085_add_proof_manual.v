Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_0812265615_p085_add Require Import p085_add_goal.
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
  assert (Hbound : 2 * i + 1 < Zlength lv) by (rewrite <- H3; lia).
  pose proof (H5 i H6 Hbound) as Hrange.
  rewrite H8.
  destruct Hrange as [Hlow Hhigh].
  destruct Hhigh as [Hmin Hmax].
  split_pures.
  - dump_pre_spatial.
    replace (Znth (i * 2 + 1) lv 0) with (Znth (2 * i + 1) lv 0).
    2: { f_equal. lia. }
    exact Hmax.
  - dump_pre_spatial.
    replace (Znth (i * 2 + 1) lv 0) with (Znth (2 * i + 1) lv 0).
    2: { f_equal. lia. }
    exact Hmin.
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
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      unfold sum_even_at_odd_upto at 2.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        lia.
      }
      simpl.
      rewrite Z2Nat.id by lia.
      replace (match i with
               | 0 => 0
               | Z.pos y' => Z.pos y'~0
               | Z.neg y' => Z.neg y'~0
               end + 1) with (i * 2 + 1) by (destruct i; simpl; lia).
      change (sum_even_at_odd_upto_nat (Z.to_nat i) lv) with (sum_even_at_odd_upto i lv).
      rewrite H.
      reflexivity.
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
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      unfold sum_even_at_odd_upto at 2.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        lia.
      }
      simpl.
      rewrite Z2Nat.id by lia.
      replace (match i with
               | 0 => 0
               | Z.pos y' => Z.pos y'~0
               | Z.neg y' => Z.neg y'~0
               end + 1) with (i * 2 + 1) by (destruct i; simpl; lia).
      change (sum_even_at_odd_upto_nat (Z.to_nat i) lv) with (sum_even_at_odd_upto i lv).
      destruct (Z.eqb_spec (Znth (i * 2 + 1) lv 0 % 2) 0).
      * exfalso.
        apply H.
        exact e.
      * reflexivity.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - unfold problem_85_spec.
    rewrite H7.
    dump_pre_spatial.
    rewrite <- H2.
    assert (Hi : i = lst_size_pre / 2).
    {
      apply Z.div_unique_pos with (r := lst_size_pre - 2 * i).
      - lia.
      - lia.
    }
    rewrite Hi.
    reflexivity.
Qed.
