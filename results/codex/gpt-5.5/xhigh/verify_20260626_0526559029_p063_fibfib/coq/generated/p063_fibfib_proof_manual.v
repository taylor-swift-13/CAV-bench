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
From SimpleC.EE.CAV.verify_20260626_0526559029_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "next")) (a + b + c)).
    cancel (&( "next") # Int |->_).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H7.
      replace ((i + 1) - 3) with (i - 2) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite H8.
      replace ((i + 1) - 2) with (i - 1) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite H6, H7, H8.
      replace ((i + 1) - 1) with i by lia.
      rewrite (fibfib_step i) by lia.
      lia.
    + dump_pre_spatial.
      intros Hnext_le.
      destruct (H3 (i + 1)) as [[Hbc_min Hbc_max] [Hnext_min Hnext_max]].
      { lia. }
      assert (Hnext_value : (a + b) + c = fibfib i)
        by (rewrite H6, H7, H8; rewrite (fibfib_step i) by lia; lia).
      rewrite Hnext_value, H7, H8.
      replace ((i + 1) - 3) with (i - 2) in * by lia.
      replace ((i + 1) - 2) with (i - 1) in * by lia.
      replace ((i + 1) - 1) with i in * by lia.
      repeat split; lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    apply problem_63_spec_of_fibfib.
    + lia.
    + rewrite H8.
      replace (i - 1) with n_pre by lia.
      reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst n_pre.
    apply problem_63_spec_base_2.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst n_pre.
    apply problem_63_spec_base_1.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst n_pre.
    apply problem_63_spec_base_0.
Qed.
