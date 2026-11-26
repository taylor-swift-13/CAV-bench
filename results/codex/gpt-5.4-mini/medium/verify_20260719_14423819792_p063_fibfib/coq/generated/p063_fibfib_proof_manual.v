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
From SimpleC.EE.CAV.verify_20260719_14423819792_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  entailer!.
  all: rewrite H3, H4, H5.
  all: (
    assert (Hbounds : 3 <= i <= n_pre) by lia;
    match goal with
    | Hstep : fibfib_step_int_range _ |- _ =>
        destruct (Hstep i Hbounds) as [[Hpair_low Hpair_high] [Htriple_low Htriple_high]]
    end;
    first [ exact Htriple_low | exact Htriple_high ]
  ).
Qed.

Lemma proof_of_p063_fibfib_safety_wit_13 : p063_fibfib_safety_wit_13.
Proof.
  pre_process.
  entailer!.
  all: rewrite H3, H4.
  all: (
    assert (Hbounds : 3 <= i <= n_pre) by lia;
    match goal with
    | Hstep : fibfib_step_int_range _ |- _ =>
        destruct (Hstep i Hbounds) as [[Hpair_low Hpair_high] [Htriple_low Htriple_high]]
    end;
    first [ exact Hpair_low | exact Hpair_high ]
  ).
Qed.

Lemma proof_of_p063_fibfib_safety_wit_14 : p063_fibfib_safety_wit_14.
Proof.
  pre_process.
  entailer!.
  split_pures.
  all: dump_pre_spatial.
  all: lia.
Qed.
