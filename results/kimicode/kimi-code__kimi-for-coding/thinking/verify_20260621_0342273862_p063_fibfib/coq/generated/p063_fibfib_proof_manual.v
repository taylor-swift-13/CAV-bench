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
From SimpleC.EE.CAV.verify_20260621_0342273862_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_11 : p063_fibfib_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst a b c.
    match goal with
      H : fibfib_step_int_range _ |- _ =>
        specialize (H i ltac:(lia));
        destruct H as [Hab Habc]
    end.
    lia.
  - dump_pre_spatial.
    subst a b c.
    match goal with
      H : fibfib_step_int_range _ |- _ =>
        specialize (H i ltac:(lia));
        destruct H as [Hab Habc]
    end.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst a b.
    match goal with
      H : fibfib_step_int_range _ |- _ =>
        specialize (H i ltac:(lia));
        destruct H as [Hab _]
    end.
    lia.
  - dump_pre_spatial.
    subst a b.
    match goal with
      H : fibfib_step_int_range _ |- _ =>
        specialize (H i ltac:(lia));
        destruct H as [Hab _]
    end.
    lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (store_int_undef_store_int (&( "next" )) ((a + b) + c)).
  repeat rewrite <- logic_equiv_andp_assoc.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + apply derivable1s_coq_prop_r; lia.
    + apply derivable1s_coq_prop_r; lia.
    + apply derivable1s_coq_prop_r; rewrite H3; replace (i + 1 - 3) with (i - 2) by lia; reflexivity.
    + apply derivable1s_coq_prop_r; rewrite H4; replace (i + 1 - 2) with (i - 1) by lia; reflexivity.
    + apply derivable1s_coq_prop_r.
      replace (i + 1 - 1) with i by lia.
      rewrite H2, H3, H4.
      rewrite (fibfib_step i) by lia.
      ring.
    + apply derivable1s_coq_prop_r; lia.
    + apply derivable1s_coq_prop_r; exact H6.
    + apply derivable1s_coq_prop_r; exact H7.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst c.
    assert (Hi : i = n_pre + 1) by lia.
    rewrite Hi.
    replace (n_pre + 1 - 1) with n_pre by lia.
    apply problem_63_spec_of_fibfib; [lia | reflexivity].
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite H.
    apply problem_63_spec_base_2.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite H.
    apply problem_63_spec_base_1.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite H.
    apply problem_63_spec_base_0.
Qed.
