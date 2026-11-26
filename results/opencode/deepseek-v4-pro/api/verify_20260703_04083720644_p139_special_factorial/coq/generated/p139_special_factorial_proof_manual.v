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
From SimpleC.EE.CAV.verify_20260703_04083720644_p139_special_factorial Require Import p139_special_factorial_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p139_special_factorial.
Local Open Scope sac.

Ltac solve_fact_bound :=
  unfold factorial, factorial_fuel;
  simpl;
  lia.

Ltac solve_bfact_bound :=
  unfold bfact_coq, bfact_fuel, factorial, factorial_fuel;
  simpl;
  lia.

Ltac destruct_i_1_8 h :=
  destruct h as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]].

Ltac solve_overflow :=
  cbv; intro; discriminate.

Lemma proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_bound : 1 <= i <= 8) by lia.
    assert (Hfact_bound : 0 <= factorial (i - 1) <= 40320).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_fact_bound. }
    rewrite <- H3 in Hfact_bound.
    destruct Hfact_bound as [Hfact_lo Hfact_hi].
    nia.
  - dump_pre_spatial.
    assert (Hi_bound : 1 <= i <= 8) by lia.
    assert (Hfact_bound : 0 <= factorial (i - 1) <= 40320).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_fact_bound. }
    rewrite <- H3 in Hfact_bound.
    destruct Hfact_bound as [Hfact_lo Hfact_hi].
    nia.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_bound : 1 <= i <= 8) by lia.
    assert (Hfact_bound : 0 <= factorial (i - 1) <= 40320).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_fact_bound. }
    assert (Hbfact_bound : 0 <= bfact_coq (i - 1) <= 125411328000).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_bfact_bound. }
    rewrite <- H3 in Hfact_bound.
    rewrite <- H4 in Hbfact_bound.
    destruct Hfact_bound as [Hfact_lo Hfact_hi].
    destruct Hbfact_bound as [Hbfact_lo Hbfact_hi].
    assert (Hfi_bound : 0 <= fact * i <= 40320 * 8).
    { nia. }
    destruct Hfi_bound as [Hfi_lo Hfi_hi].
    assert (Hprod_bound : bfact * (fact * i) <= 125411328000 * (40320 * 8)).
    { apply Z.mul_le_mono_nonneg; [lia|exact Hbfact_hi|lia|exact Hfi_hi]. }
    apply Z.le_trans with (125411328000 * (40320 * 8)); [exact Hprod_bound | solve_overflow].
  - dump_pre_spatial.
    assert (Hi_bound : 1 <= i <= 8) by lia.
    assert (Hfact_bound : 0 <= factorial (i - 1) <= 40320).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_fact_bound. }
    assert (Hbfact_bound : 0 <= bfact_coq (i - 1) <= 125411328000).
    { destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_bfact_bound. }
    rewrite <- H3 in Hfact_bound.
    rewrite <- H4 in Hbfact_bound.
    destruct Hfact_bound as [Hfact_lo Hfact_hi].
    destruct Hbfact_bound as [Hbfact_lo Hbfact_hi].
    assert (Hprod_bound : -9223372036854775808 <= bfact * (fact * i)).
    { nia. }
    exact Hprod_bound.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H3.
      assert (Hi_bound : 1 <= i <= 8) by lia.
      destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_fact_bound.
    + dump_pre_spatial.
      rewrite H3, H4.
      assert (Hi_bound : 1 <= i <= 8) by lia.
      destruct Hi_bound as [Hlo Hhi].
      assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8) by lia.
      destruct_i_1_8 Hcases; solve_bfact_bound.
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    dump_pre_spatial.
    assert (Hi_eq : i = n_pre + 1) by lia.
    subst i.
    replace (n_pre + 1 - 1) with n_pre in * by lia.
    unfold problem_139_spec.
    rewrite H4.
    reflexivity.
Qed.
