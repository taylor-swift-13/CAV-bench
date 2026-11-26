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
From SimpleC.EE.CAV.verify_20260710_00164728469_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260710_00164728469_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof.
  pre_process.
  pose proof (count_digit7_nonneg q) as Hdigit_nonneg.
  dump_pre_spatial.
  replace INT_MAX with 2147483647 by reflexivity.
  nia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  unfold fizz_buzz_safety_wit_10.
  right.
  pre_process.
  split_pures.
  - pose proof (count_digit7_nonneg q) as Hdigit_nonneg.
    dump_pre_spatial.
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof.
  pre_process.
  pose proof (count_digit7_nonneg q) as Hdigit_nonneg.
  dump_pre_spatial.
  replace INT_MAX with 2147483647 by reflexivity.
  nia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  unfold fizz_buzz_safety_wit_23.
  right.
  pre_process.
  split_pures.
  - pose proof (count_digit7_nonneg q) as Hdigit_nonneg.
    dump_pre_spatial.
    nia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  unfold fizz_buzz_entail_wit_1.
  right.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  pose proof (count_digit7_le_self i ltac:(lia)) as Hdigit_le.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  unfold fizz_buzz_entail_wit_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - pose proof (count_digit7_le_self i ltac:(lia)) as Hdigit_le.
    dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof.
  pre_process.
  assert (Hmod : q mod 10 = 7).
  { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
  pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof.
  pre_process.
  assert (Hmod : q mod 10 = 7).
  { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
  pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  unfold fizz_buzz_entail_wit_3_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + assert (Hmod : q mod 10 = 7).
      { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
      pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + assert (Hmod : q mod 10 = 7).
      { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
      pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + dump_pre_spatial.
      apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof.
  pre_process.
  assert (Hmod : q mod 10 <> 7).
  {
    intro Hmod.
    apply PreH1.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod.
  }
  pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof.
  pre_process.
  assert (Hmod : q mod 10 <> 7).
  {
    intro Hmod.
    apply PreH1.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod.
  }
  pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  unfold fizz_buzz_entail_wit_3_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + assert (Hmod : q mod 10 <> 7).
      {
        intro Hmod.
        apply PreH1.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod.
      }
      pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + assert (Hmod : q mod 10 <> 7).
      {
        intro Hmod.
        apply PreH1.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod.
      }
      pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + dump_pre_spatial.
      apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  pose proof (count_digit7_le_self i ltac:(lia)) as Hdigit_le.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  unfold fizz_buzz_entail_wit_4.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - pose proof (count_digit7_le_self i ltac:(lia)) as Hdigit_le.
    dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof.
  pre_process.
  assert (Hmod : q mod 10 = 7).
  { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
  pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof.
  pre_process.
  assert (Hmod : q mod 10 = 7).
  { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
  pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  unfold fizz_buzz_entail_wit_5_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + assert (Hmod : q mod 10 = 7).
      { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
      pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + assert (Hmod : q mod 10 = 7).
      { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
      pose proof (count_digit7_step_hit q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + dump_pre_spatial.
      apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof.
  pre_process.
  assert (Hmod : q mod 10 <> 7).
  {
    intro Hmod.
    apply PreH1.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod.
  }
  pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof.
  pre_process.
  assert (Hmod : q mod 10 <> 7).
  {
    intro Hmod.
    apply PreH1.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod.
  }
  pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
  rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  unfold fizz_buzz_entail_wit_5_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + assert (Hmod : q mod 10 <> 7).
      {
        intro Hmod.
        apply PreH1.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod.
      }
      pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + assert (Hmod : q mod 10 <> 7).
      {
        intro Hmod.
        apply PreH1.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod.
      }
      pose proof (count_digit7_step_miss q ltac:(lia) Hmod) as Hstep.
      rewrite <- (Z.quot_div_nonneg q 10) in Hstep by lia.
      dump_pre_spatial.
      nia.
    + dump_pre_spatial.
      apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  unfold fizz_buzz_entail_wit_6_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hq : q = 0) by lia.
      subst q.
      assert (Hcount0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
      rewrite Hcount0 in PreH8.
      assert (Hmod11 : i mod 11 = 0).
      { rewrite <- (Z.rem_mod_nonneg i 11) by lia. exact PreH6. }
      rewrite (fizzbuzz_upto_step_div11 i) by assumption.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hq : q = 0) by lia.
      subst q.
      assert (Hcount0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
      rewrite Hcount0 in PreH9.
      nia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  unfold fizz_buzz_entail_wit_6_2.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hq : q = 0) by lia.
      subst q.
      assert (Hcount0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
      rewrite Hcount0 in PreH9.
      assert (Hmod13 : i mod 13 = 0).
      { rewrite <- (Z.rem_mod_nonneg i 13) by lia. exact PreH6. }
      rewrite (fizzbuzz_upto_step_div13 i) by assumption.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hq : q = 0) by lia.
      subst q.
      assert (Hcount0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
      rewrite Hcount0 in PreH10.
      nia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hmod11 : i mod 11 <> 0).
  {
    intro Hmod11.
    apply PreH2.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod11.
  }
  assert (Hmod13 : i mod 13 <> 0).
  {
    intro Hmod13.
    apply PreH1.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hmod13.
  }
  rewrite (fizzbuzz_upto_step_nondiv i) by assumption.
  exact PreH6.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  unfold fizz_buzz_entail_wit_6_3.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      nia.
    + dump_pre_spatial.
      assert (Hmod11 : i mod 11 <> 0).
      {
        intro Hmod11.
        apply PreH2.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod11.
      }
      assert (Hmod13 : i mod 13 <> 0).
      {
        intro Hmod13.
        apply PreH1.
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod13.
      }
      rewrite (fizzbuzz_upto_step_nondiv i) by assumption.
      exact PreH6.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hi : i = n_pre) by lia.
  subst i.
  unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto in *.
  rewrite PreH4.
  rewrite Nat2Z.id.
  reflexivity.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  unfold fizz_buzz_return_wit_1.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (Hi : i = n_pre) by lia.
    subst i.
    unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto in *.
    rewrite PreH4.
    rewrite Nat2Z.id.
    reflexivity.
Qed.
