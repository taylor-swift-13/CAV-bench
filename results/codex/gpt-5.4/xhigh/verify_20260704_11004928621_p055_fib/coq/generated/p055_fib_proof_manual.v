Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_11004928621_p055_fib Require Import p055_fib_goal.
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
  subst a b.
  match goal with
  | Hrange : fib_step_int_range n_pre |- _ =>
      pose proof (Hrange i ltac:(lia)) as Hsum
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  subst a b.
  match goal with
  | Hrange : fib_step_int_range n_pre |- _ =>
      pose proof (Hrange i ltac:(lia)) as Hsum
  end.
  assert (Hstep : fib_seq i = fib_seq (i - 1) + fib_seq (i - 2)).
  {
    unfold fib_seq.
    rewrite !Z2Nat.inj_sub by lia.
    remember (Z.to_nat i - 2)%nat as k eqn:Hk.
    assert (Hi_nat : Z.to_nat i = S (S k)) by lia.
    rewrite Hi_nat.
    simpl fib.
    rewrite Nat2Z.inj_add.
    rewrite Z.add_comm.
    rewrite Nat.sub_0_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite Hstep.
      rewrite Z.add_comm.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_3 : p055_fib_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - apply store_int_undef_store_int.
  - subst a b c.
    split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace (i + 1 - 2) with (i - 1) by lia.
      reflexivity.
    + dump_pre_spatial.
      replace (i + 1 - 1) with i by lia.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p055_fib_entail_wit_4 : p055_fib_entail_wit_4.
Proof.
  pre_process.
  subst a b.
  assert (Hi : i = n_pre + 1) by lia.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. exact Hi.
    + dump_pre_spatial.
      rewrite Hi.
      replace (n_pre + 1 - 2) with (n_pre - 1) by lia.
      reflexivity.
    + dump_pre_spatial.
      rewrite Hi.
      replace (n_pre + 1 - 1) with n_pre by lia.
      reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  unfold problem_55_spec.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial. split; [lia | assumption].
Qed.
