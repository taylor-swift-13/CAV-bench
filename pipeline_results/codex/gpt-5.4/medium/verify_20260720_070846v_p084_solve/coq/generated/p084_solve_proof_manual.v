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
From SimpleC.EE.CAV.verify_20260720_070846v_p084_solve Require Import p084_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p084_solve.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_fill_zero_chars_entail_wit_1 : fill_zero_chars_entail_wit_1.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty a_pre 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg a_pre 0 n_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_fill_zero_chars_entail_wit_2 : fill_zero_chars_entail_wit_2.
Proof.
  pre_process.
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full a_pre (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg a_pre (i + 1) n_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
  - lia.
Qed.

Lemma proof_of_fill_zero_chars_return_wit_1 : fill_zero_chars_return_wit_1.
Proof.
  pre_process.
  assert (i = n_pre) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty a_pre n_pre).
  rewrite sepcon_emp_equiv.
  cancel (CharArray.full a_pre n_pre (repeat_Z 0 n_pre)).
Qed.

Lemma proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Proof.
  pre_process.
  assert (Hmod_lo : 0 <= x mod 10) by (apply Z.mod_pos_bound; lia).
  assert (Hmod_hi : x mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (Hmod_le : x mod 10 <= 9) by lia.
  assert (digit_sum_decimal N_pre <= 36).
  {
    unfold digit_sum_decimal.
    assert (H0a : 0 <= N_pre mod 10) by (apply Z.mod_pos_bound; lia).
    assert (H0b : N_pre mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (H1a : 0 <= (N_pre / 10) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (H1b : (N_pre / 10) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (H2a : 0 <= (N_pre / 100) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (H2b : (N_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (H3a : 0 <= (N_pre / 1000) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (H3b : (N_pre / 1000) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (H4a : 0 <= (N_pre / 10000) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (H4b : (N_pre / 10000) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    assert (N_pre mod 10 <= 9) by lia.
    assert ((N_pre / 10) mod 10 <= 9) by lia.
    assert ((N_pre / 100) mod 10 <= 9) by lia.
    assert ((N_pre / 1000) mod 10 <= 9) by lia.
    assert ((N_pre / 10000) mod 10 <= 9) by lia.
    destruct (Z.eq_dec N_pre 10000) as [-> | Hneq].
    - replace (digit_sum_decimal 10000) with 1.
      2: { vm_compute. reflexivity. }
      change (1 <= 36).
      lia.
    - assert (N_pre <= 9999) by lia.
      assert ((N_pre / 10000) mod 10 = 0).
      {
        assert (N_pre / 10000 = 0) by (apply Z.div_small; lia).
        rewrite H19.
        vm_compute.
        reflexivity.
      }
      lia.
  }
  assert (0 <= digit_sum_decimal x).
  {
    unfold digit_sum_decimal.
    assert (0 <= x mod 10) by (apply Z.mod_pos_bound; lia).
    assert (0 <= (x / 10) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (0 <= (x / 100) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (0 <= (x / 1000) mod 10) by (apply Z.mod_pos_bound; lia).
    assert (0 <= (x / 10000) mod 10) by (apply Z.mod_pos_bound; lia).
    lia.
  }
  assert (sum <= digit_sum_decimal N_pre) by lia.
  split_pures.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
Qed.

Lemma proof_of_p084_solve_safety_wit_27 : p084_solve_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_31 : p084_solve_safety_wit_31.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - repeat split_pures; dump_pre_spatial; lia || reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Proof.
  pre_process.
  assert (Hmod_lo : 0 <= x mod 10) by (apply Z.mod_pos_bound; lia).
  assert (Hmod_hi : x mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (digit_sum_decimal x = x mod 10 + digit_sum_decimal (x / 10)).
  {
    unfold digit_sum_decimal.
    replace ((x / 10) mod 10) with ((x / 10) mod 10) by reflexivity.
    replace ((x / 100) mod 10) with (((x / 10) / 10) mod 10) by nia.
    replace ((x / 1000) mod 10) with (((x / 10) / 100) mod 10) by nia.
    replace ((x / 10000) mod 10) with (((x / 10) / 1000) mod 10) by nia.
    nia.
  }
  split_pure_spatial.
  - cancel emp.
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel emp.
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Proof.
  pre_process.
  destruct (Z.eq_dec (t / 2) 0) as [Ht0 | Ht0].
  - Left.
    split_pure_spatial.
    + cancel emp.
    + repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
  - Right.
    split_pure_spatial.
    + cancel emp.
    + repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Proof.
  pre_process.
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full retval (bits + 1) (repeat_Z 0 bits ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_partial_solve_wit_4_pure : p084_solve_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p084_solve_partial_solve_wit_5_pure : p084_solve_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p084_solve_partial_solve_wit_6_pure : p084_solve_partial_solve_wit_6_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. exact H.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H6.
    rewrite H2.
    cancel (CharArray.full out ((Zlength bits) + 1) (bits ++ 0 :: nil)).
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.

Lemma proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty retval 2).
    rewrite sepcon_emp_equiv.
    unfold digit_sum_decimal, binary_chars_of_nonneg.
    simpl.
    cancel (((retval + (1 * sizeof(CHAR))) # Char |-> 0) ** ((retval + (0 * sizeof(CHAR))) # Char |-> 48)).
  - repeat split_pures; dump_pre_spatial; try lia; try reflexivity.
Qed.
