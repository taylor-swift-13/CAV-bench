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
From SimpleC.EE.CAV.verify_20260620_00502317134_p055_fib Require Import p055_fib_goal.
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
  unfold p055_fib_safety_wit_4.
  intros n_pre b a i.
  split_pures.
  - repeat Intros.
    dump_pre_spatial.
    unfold fib_step_int_range in H3.
    specialize (H3 i ltac:(lia)).
    rewrite H6, H7.
    lia.
  - repeat Intros.
    dump_pre_spatial.
    unfold fib_step_int_range in H3.
    specialize (H3 i ltac:(lia)).
    rewrite H6, H7.
    lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  unfold p055_fib_entail_wit_1.
  intros n_pre.
  entailer!.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H7.
      replace (i + 1 - 2) with (i - 1) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite H6, H7.
      replace (i + 1 - 1) with i by lia.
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
    unfold problem_55_spec.
    split; [unfold problem_55_pre in H2; lia|].
    rewrite H7.
    replace (i - 1) with n_pre by lia.
    reflexivity.
Qed.
