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
From SimpleC.EE.CAV.verify_20260617_17281120697_p063_fibfib Require Import p063_fibfib_goal.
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
  pose proof H3 i as Hstep.
  assert (3 <= i <= n_pre) by lia.
  specialize (Hstep H9).
  destruct Hstep as [_ Hsum].
  split_pures.
  - dump_pre_spatial.
    rewrite H6, H7, H8.
    lia.
  - dump_pre_spatial.
    rewrite H6, H7, H8.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  pose proof H3 i as Hstep.
  assert (3 <= i <= n_pre) by lia.
  specialize (Hstep H9).
  destruct Hstep as [Hab _].
  split_pures.
  - dump_pre_spatial.
    rewrite H6, H7.
    lia.
  - dump_pre_spatial.
    rewrite H6, H7.
    lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace (i + 1 - 3) with (i - 2) by lia.
      exact H7.
    + dump_pre_spatial.
      replace (i + 1 - 2) with (i - 1) by lia.
      exact H8.
    + dump_pre_spatial.
      replace (i + 1 - 1) with i by lia.
      pose proof fibfib_step i H4 as Hfib.
      rewrite <- H6, <- H7, <- H8 in Hfib.
      lia.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (i = n_pre + 1) by lia.
    rewrite H9 in H8.
    replace (n_pre + 1 - 1) with n_pre in H8 by lia.
    apply problem_63_spec_of_fibfib; [exact H0 | exact H8].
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
