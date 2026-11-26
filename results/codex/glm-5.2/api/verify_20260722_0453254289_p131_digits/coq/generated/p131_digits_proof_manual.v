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
From SimpleC.EE.CAV.verify_20260722_0453254289_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
From SimpleC.EE.CAV.verify_20260722_0453254289_p131_digits Require Import p131_digits_lib.
Local Open Scope sac.

Lemma proof_of_p131_digits_safety_wit_12 : p131_digits_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hrem : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
    assert (Hodd : Z.odd (Z.rem n 10) = true).
    { apply (rem_odd_iff (Z.rem n 10) Hrem). exact H. }
    assert (Hquot : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
    assert (Hprod_d : 0 <= prod * Z.rem n 10) by nia.
    assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1).
    { rewrite (digits_state_step n prod has H0). rewrite Hodd. reflexivity. }
    assert (Hds : digits_state n_pre 1 0 = tail_odd_prod n_pre) by reflexivity.
    rewrite Hds in H9.
    rewrite Hstep in H9.
    eapply Z.le_trans.
    { apply (digits_state_lower (Z.quot n 10) (prod * Z.rem n 10) Hquot Hprod_d). }
    lia.
  - dump_pre_spatial.
    assert (Hrem : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
    assert (Hprod_d : 0 <= prod * Z.rem n 10) by nia.
    lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hrem : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
  assert (Hodd : Z.odd (Z.rem n 10) = true).
  { apply (rem_odd_iff (Z.rem n 10) Hrem). exact H. }
  assert (Hquot : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
  assert (Hprod_d : 0 <= prod * Z.rem n 10) by nia.
  assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1).
  { rewrite (digits_state_step n prod has H0). rewrite Hodd. reflexivity. }
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact Hquot.
    + dump_pre_spatial. exact Hprod_d.
    + dump_pre_spatial.
      assert (Hds : digits_state n_pre 1 0 = tail_odd_prod n_pre) by reflexivity.
      rewrite Hds in H9.
      rewrite Hstep in H9.
      eapply Z.le_trans.
      { apply (digits_state_lower (Z.quot n 10) (prod * Z.rem n 10) Hquot Hprod_d). }
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Hstep in H9.
      exact H9.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hrem : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
  assert (Hodd : Z.odd (Z.rem n 10) = false).
  { destruct (Z.odd (Z.rem n 10)) eqn:E.
    - apply (rem_odd_iff (Z.rem n 10) Hrem) in E. exfalso. apply H. exact E.
    - reflexivity. }
  assert (Hquot : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
  assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) prod has).
  { rewrite (digits_state_step n prod has H0). rewrite Hodd. reflexivity. }
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact Hquot.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      rewrite Hstep in H9.
      exact H9.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - unfold problem_131_spec. dump_pre_spatial. split.
    + lia.
    + assert (Hhas1 : has = 1) by lia.
      assert (Hn0 : n = 0) by lia.
      rewrite Hn0, Hhas1 in H9.
      rewrite H9.
      unfold digits_state. cbn. reflexivity.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - unfold problem_131_spec. dump_pre_spatial. split.
    + lia.
    + assert (Hn0 : n = 0) by lia.
      rewrite Hn0, H in H9.
      rewrite H9.
      unfold digits_state. cbn. reflexivity.
Qed.
