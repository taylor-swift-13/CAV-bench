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
From SimpleC.EE.CAV.verify_20260620_14364020164_p085_add Require Import p085_add_goal.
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
  unfold add_int_range in H5.
  specialize (H5 i H6).
  assert (Hidx : 2 * i + 1 < Zlength lv) by lia.
  specialize (H5 Hidx).
  destruct H5 as [_ Hsum].
  rewrite <- H8 in Hsum.
  split_pures.
  - dump_pre_spatial.
    replace (i * 2 + 1) with (2 * i + 1) by lia.
    lia.
  - dump_pre_spatial.
    replace (i * 2 + 1) with (2 * i + 1) by lia.
    lia.
Qed. 

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hstep :
    forall i0 l0,
      0 <= i0 ->
      Z.rem (Znth (i0 * 2 + 1) l0 0) 2 = 0 ->
      sum_even_at_odd_upto (i0 + 1) l0 =
      sum_even_at_odd_upto i0 l0 + Znth (i0 * 2 + 1) l0 0).
  {
    intros i0 l0 Hi0 Heven.
    unfold sum_even_at_odd_upto.
    replace (Z.to_nat (i0 + 1)) with (S (Z.to_nat i0)).
    2: {
      replace (i0 + 1) with (Z.succ i0) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    simpl.
    replace (Z.of_nat (Z.to_nat i0)) with i0 by (symmetry; apply Z2Nat.id; lia).
    replace ((match i0 with
              | Z0 => Z0
              | Zpos y' => Zpos y'~0
              | Zneg y' => Zneg y'~0
              end) + 1) with (i0 * 2 + 1) by (destruct i0; simpl; lia).
    rewrite Heven.
    reflexivity.
  }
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
      rewrite Hstep by assumption.
      reflexivity.
Qed. 

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hstep :
    forall i0 l0,
      0 <= i0 ->
      Z.rem (Znth (i0 * 2 + 1) l0 0) 2 <> 0 ->
      sum_even_at_odd_upto (i0 + 1) l0 =
      sum_even_at_odd_upto i0 l0).
  {
    intros i0 l0 Hi0 Hodd.
    unfold sum_even_at_odd_upto.
    replace (Z.to_nat (i0 + 1)) with (S (Z.to_nat i0)).
    2: {
      replace (i0 + 1) with (Z.succ i0) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    simpl.
    replace (Z.of_nat (Z.to_nat i0)) with i0 by (symmetry; apply Z2Nat.id; lia).
    replace ((match i0 with
              | Z0 => Z0
              | Zpos y' => Zpos y'~0
              | Zneg y' => Zneg y'~0
              end) + 1) with (i0 * 2 + 1) by (destruct i0; simpl; lia).
    destruct (Z.eqb_spec (Z.rem (Znth (i0 * 2 + 1) l0 0) 2) 0).
    - contradiction.
    - reflexivity.
  }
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
      rewrite Hstep by assumption.
      reflexivity.
Qed. 

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  assert (Hhalf :
    forall i0 n0,
      0 <= n0 ->
      0 <= i0 ->
      2 * i0 <= n0 ->
      i0 * 2 + 1 >= n0 ->
      i0 = n0 / 2).
  {
    intros i0 n0 Hn0 Hi0 Hle Hge.
    assert (Hcases : 2 * i0 = n0 \/ 2 * i0 + 1 = n0) by lia.
    destruct Hcases as [Heq | Heq].
    - subst n0.
      rewrite Z.mul_comm.
      rewrite Z.div_mul by lia.
      reflexivity.
    - subst n0.
      replace (i0 * 2 + 1) with (2 * i0 + 1) by lia.
      apply Z.div_unique with (r := 1); lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    rewrite H7.
    f_equal.
    apply Hhalf; lia.
Qed. 
