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
From SimpleC.EE.CAV.verify_20260626_0206177646_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_4 : p055_fib_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H6, H7.
    specialize (H3 i ltac:(lia)).
    lia.
  - dump_pre_spatial.
    rewrite H6, H7.
    specialize (H3 i ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel (((&( "c" ))) # Int |->_).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H7.
      replace ((i + 1) - 2) with (i - 1) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite H6, H7.
      replace ((i + 1) - 1) with i by lia.
      symmetry.
      apply fib_seq_step.
      lia.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply problem_55_spec_of_fib_seq.
    + unfold problem_55_pre in H2.
      lia.
    + rewrite H7.
      replace (i - 1) with n_pre by lia.
      reflexivity.
Qed.
