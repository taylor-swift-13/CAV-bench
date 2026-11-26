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
From SimpleC.EE.CAV.proof_20260624_20444015035_p085_add Require Import p085_add_goal.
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
  pose proof (H7 i H4) as Hadd.
  assert (Hodd : 2 * i + 1 < Zlength lv) by lia.
  specialize (Hadd Hodd).
  rewrite <- H6 in Hadd.
  destruct Hadd as [_ Hadd].
  destruct Hadd as [Hadd_low Hadd_high].
  split_pures.
  - dump_pre_spatial.
    replace (i * 2 + 1) with (2 * i + 1) by lia.
    exact Hadd_high.
  - dump_pre_spatial.
    replace (i * 2 + 1) with (2 * i + 1) by lia.
    exact Hadd_low.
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
      replace s with (sum_even_at_odd_upto i lv) by (symmetry; exact H6).
      unfold sum_even_at_odd_upto.
      rewrite Z2Nat.inj_add by lia.
      rewrite Nat.add_1_r.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; reflexivity).
      remember
        (match i with
         | 0 => 0
         | Z.pos y' => Z.pos y'~0
         | Z.neg y' => Z.neg y'~0
         end + 1) as idx.
      assert (Hidx : idx = i * 2 + 1).
      { subst idx. destruct i; simpl; lia. }
      rewrite Hidx.
      rewrite H.
      reflexivity.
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
      replace s with (sum_even_at_odd_upto i lv) by (symmetry; exact H6).
      unfold sum_even_at_odd_upto.
      rewrite Z2Nat.inj_add by lia.
      rewrite Nat.add_1_r.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id by lia; reflexivity).
      remember
        (match i with
         | 0 => 0
         | Z.pos y' => Z.pos y'~0
         | Z.neg y' => Z.neg y'~0
         end + 1) as idx.
      assert (Hidx : idx = i * 2 + 1).
      { subst idx. destruct i; simpl; lia. }
      rewrite Hidx.
      destruct (((Znth (i * 2 + 1) lv 0) % 2) =? 0) eqn:Heq.
      * apply Z.eqb_eq in Heq.
        exfalso. apply H. exact Heq.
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
    f_equal.
    rewrite <- H2.
    apply Z.div_unique with (r := lst_size_pre - 2 * i); lia.
Qed.
