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
From SimpleC.EE.CAV.verify_20260617_12371867_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_3 : p085_add_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (2 * (lst_size_pre ÷ 2) <= lst_size_pre)
      by (pose proof (Z.mul_quot_le lst_size_pre 2 H ltac:(lia)) as Hmul;
          destruct Hmul as [_ Hmul]; lia).
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p085_add_safety_wit_4 : p085_add_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (2 * (lst_size_pre ÷ 2) <= lst_size_pre)
      by (pose proof (Z.mul_quot_le lst_size_pre 2 H ltac:(lia)) as Hmul;
          destruct Hmul as [_ Hmul]; lia).
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  unfold add_int_range in H7.
  assert (Hidx : 2 * i + 1 < Zlength lv) by (rewrite <- H3; lia).
  specialize (H7 i H4 Hidx) as [_ Hr].
  rewrite H8.
  replace (i * 2 + 1) with (2 * i + 1) by lia.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply Z.quot_pos; lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. reflexivity.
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
    + dump_pre_spatial. apply Z.quot_le_lower_bound; lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      subst s.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      change (match i with | 0 => 0 | Z.pos y' => Z.pos y'~0 | Z.neg y' => Z.neg y'~0 end) with (2 * i).
      replace (2 * i + 1) with (i * 2 + 1) by lia.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply Z.quot_le_lower_bound; lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      subst s.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      change (match i with | 0 => 0 | Z.pos y' => Z.pos y'~0 | Z.neg y' => Z.neg y'~0 end) with (2 * i).
      replace (2 * i + 1) with (i * 2 + 1) by lia.
      destruct (Znth (i * 2 + 1) lv 0 % 2 =? 0) eqn:Heq.
      * apply Z.eqb_eq in Heq. contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    subst s.
    f_equal.
    rewrite <- Z.quot_div_nonneg by lia.
    rewrite <- H2.
    apply Z.le_antisymm.
    + exact H4.
    + assert (lst_size_pre ÷ 2 < i + 1)
        by (apply (Z.quot_lt_upper_bound lst_size_pre 2 (i + 1)); lia).
      lia.
Qed.
