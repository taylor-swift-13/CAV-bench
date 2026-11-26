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
From SimpleC.EE.CAV.verify_20260620_02540716527_p063_fibfib Require Import p063_fibfib_goal.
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
  split_pures; dump_pre_spatial; subst;
    match goal with
    | Hrange: fibfib_step_int_range n_pre |- _ =>
        pose proof (Hrange i ltac:(lia)) as [_ Hsum]
    end; lia.
Qed. 

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; subst;
    match goal with
    | Hrange: fibfib_step_int_range n_pre |- _ =>
        pose proof (Hrange i ltac:(lia)) as [Hsum _]
    end; lia.
Qed. 

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "next" )) ((a + b) + c)).
    cancel ((( &( "next" ) )) # Int  |->_).
  - split_pures; dump_pre_spatial; subst; try lia; try assumption;
      try (unfold problem_63_pre in *; lia);
      try (replace (i + 1 - 3) with (i - 2) by lia; reflexivity);
      try (replace (i + 1 - 2) with (i - 1) by lia; reflexivity).
    replace (i + 1 - 1) with i by lia.
    rewrite (fibfib_step i) by lia.
    lia.
Qed. 

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst.
    apply problem_63_spec_of_fibfib.
    + lia.
    + assert (i = n_pre + 1) by lia.
      replace (i - 1) with n_pre by lia.
      reflexivity.
Qed. 

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst.
    apply problem_63_spec_base_2.
Qed. 

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst.
    apply problem_63_spec_base_1.
Qed. 

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    subst.
    apply problem_63_spec_base_0.
Qed. 
