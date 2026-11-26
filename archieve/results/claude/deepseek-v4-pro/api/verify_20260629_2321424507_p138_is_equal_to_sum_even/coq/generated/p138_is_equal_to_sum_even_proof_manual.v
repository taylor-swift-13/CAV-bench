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
From SimpleC.EE.CAV.verify_20260629_2321424507_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p138_is_equal_to_sum_even.
Local Open Scope sac.

Lemma rem_mod_equiv_2 : forall n, Z.rem n 2 = 0 <-> Z.modulo n 2 = 0.
Proof.
  intros n.
  assert (H2 : 2 <> 0) by lia.
  split.
  - intros Hrem0.
    apply Z.mod_divide; [lia|].
    pose proof (Z.quot_rem n 2 H2) as Hqr.
    rewrite Hrem0 in Hqr.
    rewrite Z.add_0_r in Hqr.
    exists (n ÷ 2). lia.
  - intros Hmod0.
    apply Z.mod_divide in Hmod0; [|lia].
    destruct Hmod0 as [k Hn].
    subst n.
    pose proof (Z.quot_rem (2 * k) 2 H2) as Hqr.
    rewrite Z.mul_comm in Hqr.
    rewrite (Z.quot_mul k 2 H2) in Hqr.
    lia.
Qed.

Lemma rem_nonzero_implies_mod_nonzero : forall n, Z.rem n 2 <> 0 -> Z.modulo n 2 <> 0.
Proof.
  intros n Hrem.
  intro Hmod.
  apply Hrem.
  apply rem_mod_equiv_2.
  exact Hmod.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_1 : p138_is_equal_to_sum_even_return_wit_1.
Proof.
  unfold p138_is_equal_to_sum_even_return_wit_1.
  intros n_pre.
  pureIntros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold problem_138_spec.
    split; intro Hspec.
    + exfalso. apply Hspec. reflexivity.
    + destruct Hspec as [Hge Hmod].
      apply rem_nonzero_implies_mod_nonzero in H.
      exfalso. apply H. exact Hmod.
  - apply derivable1_refl.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_2 : p138_is_equal_to_sum_even_return_wit_2.
Proof.
  unfold p138_is_equal_to_sum_even_return_wit_2.
  intros n_pre.
  pureIntros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold problem_138_spec.
    split; intro Hspec.
    + exfalso. apply Hspec. reflexivity.
    + destruct Hspec as [Hge Hmod].
      exfalso. lia.
  - apply derivable1_refl.
Qed.

Lemma proof_of_p138_is_equal_to_sum_even_return_wit_3 : p138_is_equal_to_sum_even_return_wit_3.
Proof.
  unfold p138_is_equal_to_sum_even_return_wit_3.
  intros n_pre.
  pureIntros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold problem_138_spec.
    split; intro Hspec.
    + split; [lia | apply rem_mod_equiv_2; exact H0].
    + destruct Hspec as [Hge Hmod].
      discriminate.
  - apply derivable1_refl.
Qed.

