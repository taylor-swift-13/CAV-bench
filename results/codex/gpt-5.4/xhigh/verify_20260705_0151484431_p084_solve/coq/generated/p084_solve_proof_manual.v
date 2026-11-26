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
From SimpleC.EE.CAV.verify_20260705_0151484431_p084_solve Require Import p084_solve_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p084_solve.
Local Open Scope sac.

Lemma proof_of_p084_solve_safety_wit_18 : p084_solve_safety_wit_18.
Proof.
  pre_process.
  entailer!.
  all: unfold decimal_sum_state in H12.
  all: destruct H12 as (_ & _ & Hsumx & _).
  all: pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
  all: lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_21 : p084_solve_safety_wit_21.
Proof.
  pre_process.
  entailer!.
  all: unfold decimal_sum_state in H12.
  all: destruct H12 as (_ & _ & Hsumx & _).
  all: pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
  all: lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_31 : p084_solve_safety_wit_31.
Proof.
  pre_process.
  entailer!.
  match goal with
  | Hval : decimal_sum_value ?n ?orig,
    Hstate : binary_count_state orig ?t ?bits |- _ =>
      pose proof (decimal_sum_value_le n orig ltac:(lia) Hval) as Horig_le;
      pose proof (binary_count_state_bits_le orig t bits ltac:(lia) Hstate) as Hbits_le
  end.
  lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_35 : p084_solve_safety_wit_35.
Proof.
  pre_process.
  entailer!.
  match goal with
  | Hval : decimal_sum_value ?n ?orig,
    Hstate : binary_count_state orig ?t ?bits |- _ =>
      pose proof (decimal_sum_value_le n orig ltac:(lia) Hval) as Horig_le;
      pose proof (binary_count_state_bits_le orig t bits ltac:(lia) Hstate) as Hbits_le
  end.
  lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_45 : p084_solve_safety_wit_45.
Proof.
  pre_process.
  entailer!.
  all: pose proof (Z.rem_bound_pos num 2 H9 ltac:(lia)) as Hrem.
  all: lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold decimal_sum_state.
  repeat split; try lia.
  exists (Z.to_nat N_pre).
  split; try lia.
  unfold decimal_digit_sum.
  reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_2_1 : p084_solve_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  - pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
    lia.
  - match goal with
    | Hstate : decimal_sum_state ?orig ?x ?sum |- _ =>
        exact (decimal_sum_state_step orig x sum ltac:(lia) Hstate)
    end.
  - pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
    lia.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_2_2 : p084_solve_entail_wit_2_2.
Proof.
  pre_process.
  destruct (Z_lt_ge_dec 0 (x ÷ 10)) as [Hqpos | Hqnonpos].
  - Left.
    entailer!.
    + match goal with
      | Hstate : decimal_sum_state ?orig ?x ?sum |- _ =>
          exact (decimal_sum_state_step orig x sum ltac:(lia) Hstate)
      end.
    + pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
      lia.
  - Right.
    entailer!.
    { assert (Hq0 : x ÷ 10 = 0) by
        (apply Z.le_antisymm; [lia | apply Z.quot_pos; lia]).
      pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
      assert (Hdecomp : x = 10 * (x ÷ 10) + Z.rem x 10) by
        (apply Z.quot_rem; lia).
      lia. }
    { match goal with
      | Hstate : decimal_sum_state ?orig ?x ?sum |- _ =>
          exact (decimal_sum_state_step orig x sum ltac:(lia) Hstate)
      end. }
    { pose proof (Z.rem_bound_pos x 10 H3 ltac:(lia)) as Hrem.
      lia. }
    { apply Z.quot_pos; lia. }
Qed.

Lemma proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold decimal_sum_state in H12.
  destruct H12 as (Hx & _ & _ & fuel & _ & Hsum).
  assert (x = 0) by lia.
  subst x.
  unfold decimal_sum_value.
  destruct fuel.
  - simpl in Hsum. lia.
  - simpl in Hsum. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold binary_count_state.
  repeat split; try lia.
  exists (Z.to_nat sum).
  split; try lia.
  unfold binary_digits.
  destruct (Z.leb sum 0) eqn:Hle.
  - apply Z.leb_le in Hle. lia.
  - subst bits. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Proof.
  pre_process.
  entailer!.
  - match goal with
    | Hstate : binary_count_state ?orig ?t ?bits |- _ =>
        exact (binary_count_state_step orig t bits ltac:(lia) Hstate)
    end.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (bits + 1)).
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (bits + 1)).
  - assert (Ht0 : t = 0) by lia.
    subst t.
    entailer!.
    + pose proof (decimal_sum_value_le N_pre orig ltac:(lia) H4) as Horig_le.
      pose proof (binary_count_state_bits_le orig 0 bits ltac:(lia) H14) as Hbits_le.
      lia.
    + exact (binary_count_state_zero_positive orig bits H5 H14).
Qed.

Lemma proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Proof.
  pre_process.
  rewrite repeat_Z_tail by lia.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - entailer!.
Qed.

Lemma proof_of_p084_solve_entail_wit_8 : p084_solve_entail_wit_8.
Proof.
  pre_process.
  assert (Hi : i = total + 1) by lia.
  subst i.
  rewrite repeat_Z_tail by lia.
  Right.
  Exists (repeat_Z 0 total).
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  rewrite sepcon_emp_equiv.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (repeat_Z 0 total ++ 0 :: nil)).
  - entailer!.
    + unfold binary_fill_full_state.
      split; [lia|].
      split; [lia|].
      split.
      * match goal with
        | Hstate : binary_count_state orig 0 total |- _ =>
            pose proof (binary_count_state_zero_eq orig total Hstate) as Heq
        end.
        subst bits.
        lia.
      * split.
        { unfold repeat_Z.
          rewrite Zlength_correct.
          rewrite repeat_length.
          rewrite Z2Nat.id by lia.
          match goal with
          | Hstate : binary_count_state orig 0 total |- _ =>
              pose proof (binary_count_state_zero_eq orig total Hstate) as Heq
          end.
          lia. }
        exists (Z.to_nat num).
        split; try lia.
        subst num bits.
        unfold binary_digits.
        destruct (Z.leb orig 0) eqn:Hle.
        { apply Z.leb_le in Hle. lia. }
        split.
        { rewrite sublist_self.
          2: {
            match goal with
            | Hstate : binary_count_state orig 0 total |- _ =>
                pose proof (binary_count_state_zero_eq orig total Hstate) as Heq;
                unfold binary_digits in Heq;
                rewrite Hle in Heq
            end.
            lia.
          }
          reflexivity. }
        { rewrite Zsublist_nil.
          2: {
            match goal with
            | Hstate : binary_count_state orig 0 total |- _ =>
                pose proof (binary_count_state_zero_eq orig total Hstate) as Heq;
                unfold binary_digits in Heq;
                rewrite Hle in Heq
            end.
            lia.
          }
          rewrite app_nil_r.
          reflexivity. }
    + unfold repeat_Z.
      rewrite Zlength_correct.
      rewrite repeat_length.
      rewrite Z2Nat.id by lia.
      reflexivity.
Qed.

Lemma proof_of_p084_solve_return_wit_3 : p084_solve_return_wit_3.
Proof.
  pre_process.
  Exists (48 :: nil) 1.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty retval 2).
    sep_apply_l_atomic (CharArray.seg_single retval 0 48).
    sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
    replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
    replace (1 - 0) with 1 by lia.
    sep_apply_l_atomic (CharArray.seg_single retval 1 0).
    sep_apply_l_atomic (CharArray.seg_to_full retval 1 2 (0 :: nil)).
    sep_apply_l_atomic (CharArray.full_merge_to_full retval 1 (1 + 1) (48 :: nil) (0 :: nil)).
    + split; lia.
    + cancel.
  - entailer!.
    + unfold problem_84_spec, decimal_digit_sum, base_digits.
      subst N_pre.
      reflexivity.
    + intros k [Hk0 Hk1].
      assert (k = 0) by lia.
      subst k.
      change (48 <> 0)%Z.
      discriminate.
Qed.
