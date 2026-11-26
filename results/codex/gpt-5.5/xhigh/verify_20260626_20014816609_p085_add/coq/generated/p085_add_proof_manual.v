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
From SimpleC.EE.CAV.verify_20260626_20014816609_p085_add Require Import p085_add_goal.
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
  assert (Hidx : 2 * i + 1 < Zlength lv) by (rewrite <- H3; lia).
  pose proof (H5 i H6 Hidx) as [_ Hsum_add].
  subst s.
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

Lemma proof_of_p085_add_entail_wit_2 : p085_add_entail_wit_2.
Proof.
  pre_process.
  assert (Hdiv : i = lst_size_pre ÷ 2).
  {
    apply (Z.quot_unique lst_size_pre 2 i (lst_size_pre - 2 * i));
      lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hdiv.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. rewrite H2 in Hdiv. rewrite <- Hdiv. exact H13.
Qed. 

Lemma proof_of_p085_add_entail_wit_3_1 : p085_add_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hstep : sum_even_at_odd_upto (i + 1) lv =
                  sum_even_at_odd_upto i lv + Znth (i * 2 + 1) lv 0).
  {
    unfold sum_even_at_odd_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    change (match i with
            | 0 => 0
            | Z.pos y' => Z.pos y'~0
            | Z.neg y' => Z.neg y'~0
            end) with (2 * i).
    replace (2 * i + 1) with (i * 2 + 1) by lia.
    rewrite H.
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
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H14. rewrite Hstep. reflexivity.
Qed. 

Lemma proof_of_p085_add_entail_wit_3_2 : p085_add_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hstep : sum_even_at_odd_upto (i + 1) lv =
                  sum_even_at_odd_upto i lv).
  {
    unfold sum_even_at_odd_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    change (match i with
            | 0 => 0
            | Z.pos y' => Z.pos y'~0
            | Z.neg y' => Z.neg y'~0
            end) with (2 * i).
    replace (2 * i + 1) with (i * 2 + 1) by lia.
    destruct (Z.eqb_spec (Znth (i * 2 + 1) lv 0 % 2) 0).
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
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite H14. rewrite Hstep. reflexivity.
Qed. 

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    replace (Zlength lv / 2) with (Zlength lv ÷ 2).
    + exact H9.
    + apply Z.quot_div_nonneg; lia.
Qed. 
