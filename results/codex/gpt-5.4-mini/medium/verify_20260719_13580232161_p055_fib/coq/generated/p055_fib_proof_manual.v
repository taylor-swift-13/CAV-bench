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
From SimpleC.EE.CAV.verify_20260719_13580232161_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_5 : p055_fib_safety_wit_5.
Proof.
  pre_process.
  subst a b.
  entailer!.
  - match goal with
    | Hfib : fib_step_int_range n_pre |- _ =>
        apply Hfib; lia
    end.
  - match goal with
    | Hfib : fib_step_int_range n_pre |- _ =>
        apply Hfib; lia
    end.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  subst a b.
  assert (Hrec : fib_seq i = fib_seq (i - 2) + fib_seq (i - 1)).
  {
    unfold fib_seq.
    rewrite !Z2Nat.inj_sub by lia.
    destruct (Z.to_nat i) as [| [|k]] eqn:HiNat; try lia.
    simpl.
    rewrite Nat2Z.inj_add.
    replace (k - 0)%nat with k by lia.
    reflexivity.
  }
  entailer!.
  - replace ((i + 1) - 1) with i by lia.
    rewrite <- Hrec.
    reflexivity.
  - replace ((i + 1) - 2) with (i - 1) by lia.
    reflexivity.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_55_spec.
    split.
    + lia.
    + assert (Hi : i = n_pre + 1) by lia.
      subst i.
      replace n_pre with ((n_pre + 1) - 1) by lia.
      assumption.
Qed.
