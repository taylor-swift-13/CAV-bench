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
From SimpleC.EE.CAV.verify_20260708_00332512462_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260708_00332512462_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - assert (Hqpos : 0 < q) by lia.
    assert (Hmod : q mod 10 = 7)
      by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
    pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
    pose proof (count_digit7_nonneg (q / 10)) as Hnon.
    nia.
  - lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - assert (Hqpos : 0 < q) by lia.
    assert (Hmod : q mod 10 = 7)
      by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
    pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
    pose proof (count_digit7_nonneg (q / 10)) as Hnon.
    nia.
  - lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  unfold fizz_buzz_entail_wit_2; right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    pose proof (count_digit7_le_self i PreH3) as Hdigit.
    nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  unfold fizz_buzz_entail_wit_3_1; right.
  pre_process.
  rewrite (Z.quot_div_nonneg q 10) by lia.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 = 7)
        by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
      pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
      nia.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 = 7)
        by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
      pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
      nia.
    + apply Z.div_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  unfold fizz_buzz_entail_wit_3_2; right.
  pre_process.
  rewrite (Z.quot_div_nonneg q 10) by lia.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 <> 7)
        by (intro Hm; apply PreH1; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      pose proof (count_digit7_step_miss q Hqpos Hmod) as Hstep.
      nia.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 <> 7)
        by (intro Hm; apply PreH1; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      pose proof (count_digit7_step_miss q Hqpos Hmod) as Hstep.
      nia.
    + apply Z.div_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  unfold fizz_buzz_entail_wit_4; right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    pose proof (count_digit7_le_self i PreH4) as Hdigit.
    nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  unfold fizz_buzz_entail_wit_5_1; right.
  pre_process.
  rewrite (Z.quot_div_nonneg q 10) by lia.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 = 7)
        by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
      pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
      nia.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 = 7)
        by (rewrite <- (Z.rem_mod_nonneg q 10) by lia; exact PreH1).
      pose proof (count_digit7_step_hit q Hqpos Hmod) as Hstep.
      nia.
    + apply Z.div_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  unfold fizz_buzz_entail_wit_5_2; right.
  pre_process.
  rewrite (Z.quot_div_nonneg q 10) by lia.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 <> 7)
        by (intro Hm; apply PreH1; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      pose proof (count_digit7_step_miss q Hqpos Hmod) as Hstep.
      nia.
    + assert (Hqpos : 0 < q) by lia.
      assert (Hmod : q mod 10 <> 7)
        by (intro Hm; apply PreH1; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      pose proof (count_digit7_step_miss q Hqpos Hmod) as Hstep.
      nia.
    + apply Z.div_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  unfold fizz_buzz_entail_wit_6_1; right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      assert (Hq0 : q = 0) by lia;
      subst q;
      assert (Hcd0 : count_digit7 0 = 0) by reflexivity;
      rewrite Hcd0 in *;
      assert (Hmod11 : i mod 11 = 0)
        by (rewrite <- (Z.rem_mod_nonneg i 11) by lia; exact PreH6);
      try rewrite (fizzbuzz_upto_step_div11 i PreH3 Hmod11);
      nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  unfold fizz_buzz_entail_wit_6_2; right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial;
      assert (Hq0 : q = 0) by lia;
      subst q;
      assert (Hcd0 : count_digit7 0 = 0) by reflexivity;
      rewrite Hcd0 in *;
      assert (Hmod13 : i mod 13 = 0)
        by (rewrite <- (Z.rem_mod_nonneg i 13) by lia; exact PreH6);
      try rewrite (fizzbuzz_upto_step_div13 i PreH3 Hmod13);
      nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  unfold fizz_buzz_entail_wit_6_3; right.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + nia.
    + assert (Hmod11 : i mod 11 <> 0)
        by (intro Hm; apply PreH2; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      assert (Hmod13 : i mod 13 <> 0)
        by (intro Hm; apply PreH1; rewrite Z.rem_mod_nonneg by lia; exact Hm).
      rewrite (fizzbuzz_upto_step_nondiv i PreH4 Hmod11 Hmod13).
      nia.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (Hi : i = n_pre) by lia.
    subst i.
    subst count.
    unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto.
    rewrite Nat2Z.id.
    reflexivity.
Qed.
