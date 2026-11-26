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
From SimpleC.EE.CAV.verify_20260615_22243120381_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p128_prod_signs.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
  rewrite Zsublist_nil by lia.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - unfold problem_128_spec.
    rewrite H in H2.
    symmetry in H2.
    apply Zlength_nil_inv in H2.
    subst input_l.
    simpl.
    entailer!.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  pre_process.
  unfold prod_signs_int_range in H6.
  destruct H6 as [_ Hsum_bound].
  unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix in H7.
  destruct H7 as [_ [Hsum_eq _]].
  assert (Hbound : 0 <= sum_abs_prefix (i + 1) input_l <= INT_MAX).
  {
    apply Hsum_bound.
    rewrite <- H4.
    lia.
  }
  assert (Hstep : sum_abs_prefix (i + 1) input_l = sum + retval).
  {
    rewrite Hsum_eq, H.
    unfold sum_abs_prefix.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite map_app.
    rewrite fold_right_app.
    rewrite (sublist_single 0 i input_l) by lia.
    simpl.
    assert (Hfold :
      forall xs : list Z,
        fold_right Z.add (retval + 0) xs = fold_right Z.add 0 xs + retval).
    {
      intros xs.
      induction xs as [|a tl IH]; simpl; lia.
    }
    rewrite <- H.
    apply Hfold.
  }
  rewrite Hstep in Hbound.
  entailer!.
Qed.
