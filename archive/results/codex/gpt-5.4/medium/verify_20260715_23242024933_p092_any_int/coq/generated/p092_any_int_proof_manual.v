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
From SimpleC.EE.CAV.verify_20260715_23242024933_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.verify_20260715_23242024933_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  left.
  intros.
  split_pures.
  all: dump_pre_spatial.
  all: unfold problem_92_pre_z in PreH4.
  all: lia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  left.
  intros.
  split_pures.
  all: dump_pre_spatial.
  all: unfold problem_92_pre_z in PreH5.
  all: lia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  left.
  intros.
  split_pures.
  all: dump_pre_spatial.
  all: unfold problem_92_pre_z in PreH6.
  all: lia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [reflexivity |].
    intros (_ & _ & _ & Hor).
    destruct Hor as [Habc | [Hbac | Hcab]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z in *.
    assert (Ha : a_is_int_pre = 1) by (unfold problem_92_pre_z in PreH6; lia).
    assert (Hb : b_is_int_pre = 1) by (unfold problem_92_pre_z in PreH6; lia).
    assert (Hc : c_is_int_pre = 1) by (unfold problem_92_pre_z in PreH6; lia).
    left.
    split; [reflexivity |].
    repeat split; try assumption.
    right; left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z in *.
    assert (Ha : a_is_int_pre = 1) by (unfold problem_92_pre_z in PreH5; lia).
    assert (Hb : b_is_int_pre = 1) by (unfold problem_92_pre_z in PreH5; lia).
    assert (Hc : c_is_int_pre = 1) by (unfold problem_92_pre_z in PreH5; lia).
    left.
    split; [reflexivity |].
    repeat split; try assumption.
    left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z in *.
    assert (Ha : a_is_int_pre = 1) by (unfold problem_92_pre_z in PreH7; lia).
    assert (Hb : b_is_int_pre = 1) by (unfold problem_92_pre_z in PreH7; lia).
    assert (Hc : c_is_int_pre = 1) by (unfold problem_92_pre_z in PreH7; lia).
    left.
    split; [reflexivity |].
    repeat split; try assumption.
    right; right; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [reflexivity |].
    intros (_ & _ & Hc & _).
    lia.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [reflexivity |].
    intros (_ & Hb & _ & _).
    lia.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - unfold problem_92_spec_z, problem_92_math_z.
    right.
    split; [reflexivity |].
    intros (Ha & _ & _ & _).
    lia.
Qed.
