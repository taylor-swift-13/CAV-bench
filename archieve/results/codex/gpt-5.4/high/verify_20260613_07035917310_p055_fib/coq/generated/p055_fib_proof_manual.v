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
From SimpleC.EE.CAV.verify_20260613_07035917310_p055_fib Require Import p055_fib_goal.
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
    repeat match goal with
           | H : a = _ |- _ => rewrite H
           | H : b = _ |- _ => rewrite H
           end.
    match goal with
    | H : fib_step_int_range n_pre |- _ =>
        unfold fib_step_int_range in H;
        pose proof (H i ltac:(lia))
    end.
    lia.
  - dump_pre_spatial.
    repeat match goal with
           | H : a = _ |- _ => rewrite H
           | H : b = _ |- _ => rewrite H
           end.
    match goal with
    | H : fib_step_int_range n_pre |- _ =>
        unfold fib_step_int_range in H;
        pose proof (H i ltac:(lia))
    end.
    lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  assert (Hfuel_exact :
            forall fuel m,
              (m <= fuel)%nat ->
              fib_seq_fuel fuel (Z.of_nat m) = Z.of_nat (fib m)).
  {
    induction fuel as [| fuel IH].
    - intros m Hle.
      assert (m = 0)%nat by lia.
      subst m.
      cbn [fib_seq_fuel fib].
      reflexivity.
    - intros m Hle.
      destruct m as [| m].
      + cbn [fib_seq_fuel fib].
        reflexivity.
      + destruct m as [| m].
        * cbn [fib_seq_fuel fib].
          reflexivity.
        * cbn [fib_seq_fuel fib].
          replace (Z.of_nat (S (S m)) =? 0)%Z with false.
          2:{ symmetry. apply Z.eqb_neq. lia. }
          replace (Z.of_nat (S (S m)) =? 1)%Z with false.
          2:{ symmetry. apply Z.eqb_neq. lia. }
          replace (Z.of_nat (S (S m)) - 1) with (Z.of_nat (S m)) by lia.
          replace (Z.of_nat (S (S m)) - 2) with (Z.of_nat m) by lia.
          rewrite (IH (S m)) by lia.
          rewrite (IH m) by lia.
          cbn [fib].
          rewrite Nat2Z.inj_add.
          lia.
  }
  assert (Hfib_step :
            forall k,
              2 <= k ->
              fib_seq k = fib_seq (k - 1) + fib_seq (k - 2)).
  {
    intros k Hk.
    set (m := Z.to_nat (k - 2)).
    assert (Hk_eq : k = Z.of_nat m + 2).
    {
      subst m.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite Hk_eq.
    replace (Z.of_nat m + 2) with (Z.of_nat (S (S m))) by lia.
    replace (Z.of_nat m + 2 - 1) with (Z.of_nat (S m)) by lia.
    replace (Z.of_nat m + 2 - 2) with (Z.of_nat m) by lia.
    unfold fib_seq.
    replace (Z.to_nat (Z.of_nat (S (S m)))) with (S (S m)) by lia.
    replace (Z.to_nat (Z.of_nat (S (S m)) - 1)) with (S m) by lia.
    replace (Z.of_nat (S (S m)) - 1) with (Z.of_nat (S m)) by lia.
    replace (Z.to_nat (Z.of_nat (S (S m)) - 2)) with m by lia.
    replace (Z.of_nat (S (S m)) - 2) with (Z.of_nat m) by lia.
    rewrite (Hfuel_exact (S (S m)) (S (S m))) by lia.
    rewrite (Hfuel_exact (S m) (S m)) by lia.
    rewrite (Hfuel_exact m m) by lia.
    cbn [fib].
    rewrite Nat2Z.inj_add.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; try lia.
    + assumption.
    + repeat match goal with
             | H : a = _ |- _ => rewrite H
             | H : b = _ |- _ => rewrite H
             end.
      rewrite (Hfib_step i) by lia.
      lia.
    + repeat match goal with
             | H : a = _ |- _ => rewrite H
             | H : b = _ |- _ => rewrite H
             end.
      rewrite (Hfib_step i) by lia.
      lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_3 : p055_fib_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply store_int_undef_store_int.
    cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      replace ((i + 1) - 2) with (i - 1) by lia.
      assumption.
    + dump_pre_spatial.
      replace ((i + 1) - 1) with i by lia.
      exact H5.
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
      rewrite Hi in H6.
      replace (n_pre + 1 - 1) with n_pre in H6 by lia.
      exact H6.
Qed.
