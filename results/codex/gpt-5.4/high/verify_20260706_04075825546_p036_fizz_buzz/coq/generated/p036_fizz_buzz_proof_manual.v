Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260706_04075825546_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_04075825546_p036_fizz_buzz.p036_fizz_buzz_lib.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_11 : fizz_buzz_safety_wit_11.
Proof.
  left.
  pre_process_default.
  entailer!.
  assert (i <= 46339) by lia.
  pose proof (count_digit7_nonneg cur).
  nia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_24 : fizz_buzz_safety_wit_24.
Proof.
  left.
  pre_process_default.
  entailer!.
  assert (i <= 46339) by lia.
  pose proof (count_digit7_nonneg cur).
  nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  destruct (Z.eq_dec i 0) as [-> | Hi].
  - rewrite count_digit7_0. lia.
  - assert (11 <= i).
    {
      apply Z.rem_divide in PreH1; try lia.
      destruct PreH1 as [k Hk].
      nia.
    }
    pose proof count_digit7_le_6 i.
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  - apply Z.quot_pos; lia.
  - apply Z.quot_le_upper_bound; lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 = 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = 1 + count_digit7 (cur / 10))
      by (apply count_digit7_peel_eq7; lia).
    lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 = 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = 1 + count_digit7 (cur / 10))
      by (apply count_digit7_peel_eq7; lia).
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  - apply Z.quot_pos; lia.
  - apply Z.quot_le_upper_bound; lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 <> 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = count_digit7 (cur / 10))
      by (apply count_digit7_peel_neq7; lia).
    lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 <> 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = count_digit7 (cur / 10))
      by (apply count_digit7_peel_neq7; lia).
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  right.
  pre_process_default.
  entailer!.
  pose proof count_digit7_le_6 i.
  assert (13 <= i).
  {
    assert (i <> 0).
    {
      intro Hi0.
      subst i.
      rewrite Z.rem_0_l in PreH2 by lia.
      contradiction.
    }
    apply Z.rem_divide in PreH1; try lia.
    destruct PreH1 as [k Hk].
    nia.
  }
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  - apply Z.quot_pos; lia.
  - apply Z.quot_le_upper_bound; lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 = 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = 1 + count_digit7 (cur / 10))
      by (apply count_digit7_peel_eq7; lia).
    lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 = 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = 1 + count_digit7 (cur / 10))
      by (apply count_digit7_peel_eq7; lia).
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  - apply Z.quot_pos; lia.
  - apply Z.quot_le_upper_bound; lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 <> 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = count_digit7 (cur / 10))
      by (apply count_digit7_peel_neq7; lia).
    lia.
  - assert (Hq : cur ÷ 10 = cur / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hq.
    assert (Hrem : cur mod 10 <> 7).
    {
      rewrite (Z.rem_mod_nonneg cur 10) in PreH1 by lia.
      exact PreH1.
    }
    assert (count_digit7 cur = count_digit7 (cur / 10))
      by (apply count_digit7_peel_neq7; lia).
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  - assert (cur = 0) by lia.
    subst cur.
    rewrite count_digit7_0 in PreH11.
    assert (Hmod11 : i mod 11 = 0).
    {
      rewrite <- (Z.rem_mod_nonneg i 11) by lia.
      exact PreH8.
    }
    rewrite (fizzbuzz_upto_succ_div11 i PreH5 Hmod11).
    lia.
  - assert (cur = 0) by lia.
    subst cur.
    rewrite count_digit7_0 in PreH12.
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  right.
  pre_process_default.
  entailer!.
  - assert (cur = 0) by lia.
    subst cur.
    rewrite count_digit7_0 in PreH12.
    assert (Hmod13 : i mod 13 = 0).
    {
      rewrite <- (Z.rem_mod_nonneg i 13) by lia.
      exact PreH8.
    }
    assert (Hmod11_neq : i mod 11 <> 0).
    {
      intro Hmod11.
      apply PreH9.
      rewrite (Z.rem_mod_nonneg i 11) by lia.
      exact Hmod11.
    }
    rewrite (fizzbuzz_upto_succ_div13_only i PreH5 Hmod13 Hmod11_neq).
    lia.
  - assert (cur = 0) by lia.
    subst cur.
    rewrite count_digit7_0 in PreH13.
    lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  right.
  pre_process_default.
  entailer!.
  - assert (Hmod13_neq : i mod 13 <> 0).
    {
      intro Hmod13.
      apply PreH1.
      rewrite (Z.rem_mod_nonneg i 13) by lia.
      exact Hmod13.
    }
    assert (Hmod11_neq : i mod 11 <> 0).
    {
      intro Hmod11.
      apply PreH2.
      rewrite (Z.rem_mod_nonneg i 11) by lia.
      exact Hmod11.
    }
    rewrite (fizzbuzz_upto_succ_other i PreH6 Hmod11_neq Hmod13_neq).
    exact PreH9.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  right.
  pre_process_default; try entailer!.
  assert (i = n_pre) by lia.
  subst i.
  unfold problem_36_spec_z.
  lia.
Qed.
