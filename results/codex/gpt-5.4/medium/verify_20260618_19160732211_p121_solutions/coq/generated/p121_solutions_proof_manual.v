Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_19160732211_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  entailer!.
  unfold sum_odd_at_even_int_range in H5.
  - rewrite H8.
    rewrite H3 in H0.
    replace (i * 2) with (2 * i) by lia.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hlt).
    destruct H5 as [_ [Hlow _]].
    exact Hlow.
  - rewrite H8.
    rewrite H3 in H0.
    replace (i * 2) with (2 * i) by lia.
    assert (Hlt : 2 * i < Zlength lv) by lia.
    specialize (H5 i H6 Hlt).
    destruct H5 as [_ [_ Hhigh]].
    exact Hhigh.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + lia.
    + lia.
    assert (Hstep: forall j,
      0 <= j ->
      sum_odd_at_even_upto (j + 1) lv =
        (if Z.eqb (Z.rem (Znth (2 * j) lv 0) 2) 1
         then sum_odd_at_even_upto j lv + Znth (2 * j) lv 0
         else sum_odd_at_even_upto j lv)).
    {
      intros j Hj.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat j)) with j by (symmetry; apply Z2Nat.id; lia).
      reflexivity.
    }
    replace (sum_odd_at_even_upto (i + 1) lv)
      with
        (if Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1
         then sum_odd_at_even_upto i lv + Znth (2 * i) lv 0
         else sum_odd_at_even_upto i lv)
      by (symmetry; apply Hstep; lia).
    rewrite H8.
    destruct (Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1) eqn:Heq.
    + reflexivity.
    + apply Z.eqb_neq in Heq. lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - repeat split.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + lia.
    + lia.
    assert (Hstep: forall j,
      0 <= j ->
      sum_odd_at_even_upto (j + 1) lv =
        (if Z.eqb (Z.rem (Znth (2 * j) lv 0) 2) 1
         then sum_odd_at_even_upto j lv + Znth (2 * j) lv 0
         else sum_odd_at_even_upto j lv)).
    {
      intros j Hj.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat j)) with j by (symmetry; apply Z2Nat.id; lia).
      reflexivity.
    }
    replace (sum_odd_at_even_upto (i + 1) lv)
      with
        (if Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1
         then sum_odd_at_even_upto i lv + Znth (2 * i) lv 0
         else sum_odd_at_even_upto i lv)
      by (symmetry; apply Hstep; lia).
    rewrite H8.
    destruct (Z.eqb (Z.rem (Znth (2 * i) lv 0) 2) 1) eqn:Heq.
    + apply Z.eqb_eq in Heq. lia.
    + reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - unfold problem_121_spec.
    rewrite H8.
    assert (Hstep: forall j,
      0 <= j ->
      sum_odd_at_even_upto (j + 1) lv =
        (if Z.eqb (Z.rem (Znth (2 * j) lv 0) 2) 1
         then sum_odd_at_even_upto j lv + Znth (2 * j) lv 0
         else sum_odd_at_even_upto j lv)).
    {
      intros j Hj.
      unfold sum_odd_at_even_upto.
      replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat j)) with j by (symmetry; apply Z2Nat.id; lia).
      reflexivity.
    }
    assert (Hextend_nat:
      forall k,
      sum_odd_at_even_upto (i + Z.of_nat k) lv =
      sum_odd_at_even_upto i lv).
    {
      intro k.
      induction k as [|k IH].
      - replace (i + 0) with i by lia. reflexivity.
      - rewrite Nat2Z.inj_succ.
        replace (i + (Z.of_nat k + 1)) with ((i + Z.of_nat k) + 1) by lia.
        rewrite Hstep by lia.
        rewrite IH.
        assert (HZnth0: Znth (2 * (i + Z.of_nat k)) lv 0 = 0).
        {
          unfold Znth.
          rewrite nth_overflow.
          - reflexivity.
          - rewrite Zlength_correct. lia.
        }
        rewrite HZnth0.
        rewrite Z.rem_0_l by lia.
        reflexivity.
    }
    assert (Hdecomp: lst_size_pre = i + Z.of_nat (Z.to_nat (lst_size_pre - i))).
    {
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite Hdecomp.
    symmetry.
    apply Hextend_nat.
Qed.

Lemma proof_of_p121_solutions_partial_solve_wit_1 : p121_solutions_partial_solve_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i lst_pre (i * 2) lst_size_pre lv 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i lst_pre (i * 2) 0 lst_size_pre lv).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cancel.
Qed.

Lemma proof_of_p121_solutions_partial_solve_wit_2 : p121_solutions_partial_solve_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i lst_pre (i * 2) lst_size_pre lv 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i lst_pre (i * 2) 0 lst_size_pre lv).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p Hv.
    subst v.
    cancel.
Qed.
