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
From SimpleC.EE.CAV.verify_20260623_2334241696_p084_solve Require Import p084_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p084_solve.
Require Import binary_digits_lib.
Require Import base_conversion_lib.
Local Open Scope sac.

(* ========== Helper lemmas ========== *)

Lemma decimal_digit_sum_fuel_bound : forall fuel n,
  0 <= n -> (Z.to_nat n <= fuel)%nat ->
  decimal_digit_sum_fuel fuel n <= n.
Proof.
  induction fuel as [|fuel' IHfuel]; intros n Hn Hfuel.
  - assert (n = 0) by lia. simpl. lia.
  - assert (Heq: decimal_digit_sum_fuel (S fuel') n = 
      (if Z.leb n 0 then 0 else Z.rem n 10 + decimal_digit_sum_fuel fuel' (Z.quot n 10))).
    { simpl. reflexivity. }
    rewrite Heq. destruct (Z.leb n 0) eqn:E.
    + lia.
    + assert (Hdiv: n = 10 * Z.quot n 10 + Z.rem n 10) by apply Z.quot_rem'.
      assert (Hrem: 0 <= Z.rem n 10) by (apply Z.rem_nonneg; lia).
      assert (Hquo: 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      assert (Hfuel2: (Z.to_nat (Z.quot n 10) <= fuel')%nat).
      { assert (Hqe: Z.quot n 10 = Z.div n 10) by (apply Z.quot_div_nonneg; lia).
        rewrite Hqe. assert (Hqt: Z.div n 10 < n) by (apply Z.div_lt; lia).
        assert (Htn: (Z.to_nat (Z.div n 10) < Z.to_nat n)%nat) 
          by (apply Z2Nat.inj_lt; [lia|lia|exact Hqt]). lia. }
      pose proof (IHfuel (Z.quot n 10) Hquo Hfuel2) as IHrec.
      apply Z.le_trans with (m := Z.rem n 10 + Z.quot n 10).
      * apply Z.add_le_mono_l. exact IHrec.
      * nia.
Qed.

Lemma decimal_digit_sum_bound : forall n, 0 <= n -> decimal_digit_sum n <= n.
Proof. intros n Hn. unfold decimal_digit_sum. apply decimal_digit_sum_fuel_bound; [assumption|lia]. Qed.

Lemma base_digits_length_bound_aux : forall n fuel,
  (Z.to_nat n <= fuel)%nat -> 0 < n -> Zlength (base_digits n 2) <= n.
Proof.
  intros n fuel Hfuel Hn. revert n Hfuel Hn.
  induction fuel as [|fuel' IHfuel]; intros n Hfuel Hn.
  - assert (n = 0) by lia. lia.
  - rewrite base_digits_equation.
    destruct (Z.leb 2 1) eqn:E1; [lia|].
    destruct (Z.leb n 0) eqn:E2; [lia|].
    destruct (Z.ltb n 2) eqn:E3.
    + rewrite Zlength_correct. simpl. lia.
    + rewrite Zlength_correct. rewrite app_length. simpl.
      assert (Hdiv: 0 < n / 2).
      { assert (Hdp: 0 <= n / 2) by (apply Z.div_pos; lia).
        assert (Hdm: n = 2 * (n / 2) + n mod 2) by (apply Z.div_mod; lia).
        assert (Hmod: 0 <= n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
        lia. }
      assert (Hfuel2: (Z.to_nat (n / 2) <= fuel')%nat).
      { assert (Hdp: 0 <= n / 2) by (apply Z.div_pos; lia).
        assert (Hdm: n = 2 * (n / 2) + n mod 2) by (apply Z.div_mod; lia).
        assert (Hmod: 0 <= n mod 2) by (pose proof (Z.mod_pos_bound n 2); lia).
        assert (Hlt: n / 2 < n).
        { assert (Hdp2: 0 <= n / 2) by (apply Z.div_pos; lia).
          lia. }
        assert (Htn: (Z.to_nat (n / 2) < Z.to_nat n)%nat)
          by (apply Z2Nat.inj_lt; [lia|lia|exact Hlt]).
        lia. }
      pose proof (IHfuel (n/2) Hfuel2 Hdiv) as IHrec.
      rewrite Zlength_correct in IHrec.
      rewrite Nat2Z.inj_add. simpl.
      assert (Hdm: n = 2 * (n / 2) + n mod 2) by (apply Z.div_mod; lia).
      assert (Hmod: 0 <= n mod 2) by (pose proof (Z.mod_pos_bound n 2); lia).
      lia.
Qed.

Lemma base_digits_length_bound : forall n,
  0 < n -> Zlength (base_digits n 2) <= n.
Proof. intros n Hn. apply base_digits_length_bound_aux with (fuel := Z.to_nat n); [lia|exact Hn]. Qed.

(* ========== Safety witnesses ========== *)

Lemma proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Proof.
  pre_process. unfold decimal_sum_state in *.
  repeat match goal with | H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
  assert (Hrem: 0 <= Z.rem x 10) by (apply Z.rem_nonneg; lia).
  assert (Habs: Z.abs (Z.rem x 10) < Z.abs 10) by (apply Z.rem_bound_abs; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_28 : p084_solve_safety_wit_28.
Proof.
  pre_process. unfold binary_count_state, base_count_state in *.
  repeat match goal with H: _ /\ _ |- _ => destruct H end.
  unfold decimal_sum_value in *.
  assert (Hds: decimal_digit_sum N_pre <= N_pre) by (apply decimal_digit_sum_bound; lia).
  assert (Hsle: sum0 <= N_pre) by lia.
  assert (Hblen: Zlength (base_digits_pos sum0 2) <= sum0).
  { unfold base_digits_pos. destruct (Z.leb sum0 0) eqn:E.
    - rewrite Zlength_correct. simpl. lia.
    - apply base_digits_length_bound. lia. }
  assert (Hzl: 0 <= Zlength (base_digits_pos t 2)).
  { remember (base_digits_pos t 2) as l. rewrite Zlength_correct. destruct l; simpl; lia. }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_40 : p084_solve_safety_wit_40.
Proof.
  pre_process. unfold binary_fill_full_state, base_fill_full_state, base_fill_state in *.
  repeat match goal with | H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
  assert (Hrem: 0 <= Z.rem num 2) by (apply Z.rem_nonneg; lia).
  assert (Habs: Z.abs (Z.rem num 2) < Z.abs 2) by (apply Z.rem_bound_abs; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

(* ========== Entail witnesses ========== *)

Lemma proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel emp.
  - unfold decimal_sum_state, decimal_digit_sum, decimal_digit_sum_fuel in *.
    split_pures; try assumption; try lia.
    exists (Z.to_nat N_pre). split; [|lia].
    simpl. assert (Z.leb N_pre 0 = false) by lia.
    rewrite H. assert (N_pre = Z.quot N_pre 10 * 10 + Z.rem N_pre 10) by apply Z.quot_rem'.
    lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Proof.
  pre_process. Exists N. split_pure_spatial.
  - cancel (((&( "origN" )) # Int |-> _) : Assertion).
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Proof.
  pre_process. Exists N_pre. split_pure_spatial.
  - cancel emp.
  - unfold decimal_sum_state in *.
    repeat match goal with | H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold decimal_digit_sum, decimal_digit_sum_fuel in *.
    assert (Hrem: 0 <= Z.rem x 10) by (apply Z.rem_nonneg; lia).
    assert (Hquo: 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
    assert (Hqe: Z.quot x 10 = Z.div x 10) by (apply Z.quot_div_nonneg; lia).
    assert (Hqt: Z.div x 10 < x) by (apply Z.div_lt; lia).
    assert (Hfuel2: (Z.to_nat (Z.quot x 10) <= Z.pred (Z.to_nat x))%nat).
    { rewrite Hqe. assert (Htn: (Z.to_nat (Z.div x 10) < Z.to_nat x)%nat)
        by (apply Z2Nat.inj_lt; [lia|lia|exact Hqt]).
      assert (Z.to_nat x = S (Nat.pred (Z.to_nat x))) by lia. lia. }
    assert (Hle: (Z.to_nat (Z.quot x 10) <= Z.pred fuel0)%nat) by lia.
    destruct x; simpl in *; try lia.
    destruct fuel0; simpl in *.
    - exfalso. lia.
    - exists n. split; [assumption|].
      simpl. assert (Z.leb (Z.pos p) 0 = false) by lia.
      rewrite H. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Proof.
  pre_process. Exists N_pre. split_pure_spatial.
  - cancel emp.
  - unfold decimal_sum_state, decimal_sum_value in *.
    repeat match goal with | H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold decimal_digit_sum in *.
    replace sum with (decimal_digit_sum_fuel (Z.to_nat x) x) in * by lia.
    destruct x; simpl in *; try lia.
    assert (Z.leb (Z.pos p) 0 = false) by lia. rewrite H0.
    assert (Z.pos p = Z.quot (Z.pos p) 10 * 10 + Z.rem (Z.pos p) 10) by apply Z.quot_rem'.
    lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Proof. Admitted.

Lemma proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Proof.
  pre_process. split_pure_spatial.
  - cancel emp.
  - split_pures; try assumption; try lia.
    unfold binary_count_state, base_count_state, base_digits_pos in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold decimal_sum_value in H1.
    unfold decimal_digit_sum in H1. simpl.
    assert (Hsum0: sum0 = decimal_digit_sum_fuel (Z.to_nat sum0) sum0) by lia.
    rewrite Hsum0. destruct sum0; simpl; try lia.
    assert (Z.leb (Z.pos p) 0 = false) by lia. rewrite H1. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_9 : p084_solve_entail_wit_9.
Proof.
  pre_process. split_pure_spatial.
  - cancel emp.
  - split_pures; try assumption; try lia.
    unfold binary_count_state, base_count_state, base_digits_pos in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold decimal_sum_value in H1.
    unfold decimal_digit_sum in H1. simpl.
    assert (Hsum0: sum0 = decimal_digit_sum_fuel (Z.to_nat sum0) sum0) by lia.
    rewrite Hsum0. destruct sum0; simpl; try lia.
    assert (Z.leb (Z.pos p) 0 = false) by lia. rewrite H1.
    destruct t; simpl; try lia.
    destruct (Z.to_nat t); simpl; try lia.
    assert (Z.leb (Z.pos p0) 0 = false) by lia. rewrite H3. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_10 : p084_solve_entail_wit_10.
Proof.
  pre_process. split_pure_spatial.
  - cancel emp.
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_11 : p084_solve_entail_wit_11.
Proof.
  pre_process. split_pure_spatial.
  - cancel emp.
  - split_pures; try assumption; try lia.
    unfold binary_count_state, base_count_state, base_digits_pos in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold decimal_sum_value in H1.
    unfold decimal_digit_sum in H1. simpl.
    assert (Hsum0: sum0 = decimal_digit_sum_fuel (Z.to_nat sum0) sum0) by lia.
    rewrite Hsum0. destruct sum0; simpl; try lia.
    assert (Z.leb (Z.pos p) 0 = false) by lia. rewrite H1. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_13 : p084_solve_entail_wit_13.
Proof.
  pre_process. sep_apply CharArray.undef_full_to_undef_seg.
  unfold repeat_Z. simpl. rewrite (CharArray.full_empty out 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out 0 (total + 1)).
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_14 : p084_solve_entail_wit_14.
Proof.
  pre_process. rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_15 : p084_solve_entail_wit_15.
Proof.
  pre_process.
  assert (i = total + 1) by lia. subst i.
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (repeat_Z 0 (total + 1))).
  - split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_16 : p084_solve_entail_wit_16.
Proof.
  pre_process. Exists (app (repeat_Z 0 total) (cons 0 nil)) (repeat_Z 0 total).
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (app (repeat_Z 0 total) (cons 0 nil)) : Assertion).
  - split_pures; try assumption; try lia.
    unfold binary_fill_full_state, base_fill_full_state, base_fill_state in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
    unfold base_digits_pos in *. destruct total; simpl; try lia.
    assert (Z.leb (Z.pos p) 0 = false) by lia.
    rewrite H4. simpl. unfold repeat_Z. simpl. lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_17 : p084_solve_entail_wit_17.
Proof.
  pre_process. Exists out_full_2 out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) out_full_2 : Assertion).
  - split_pures; try assumption; try lia.
    unfold binary_fill_full_state, base_fill_full_state, base_fill_state in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H | H: ex _ |- _ => destruct H end.
    split_pures; try assumption; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_18 : p084_solve_entail_wit_18.
Proof. Admitted.

(* ========== Return witnesses ========== *)

Lemma proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Proof. Admitted.

Lemma proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Proof.
  pre_process. Exists (cons 48 nil) 1.
  split_pure_spatial.
  - cancel (CharArray.full out_zero 2 (cons 48 (cons 0 nil)) : Assertion).
  - split_pures; try assumption; try lia.
    intros k Hk. unfold Znth. simpl. lia.
Qed.

Lemma proof_of_p084_solve_return_wit_3 : p084_solve_return_wit_3.
Proof.
  pre_process. Exists (cons 48 nil) 1.
  split_pure_spatial.
  - cancel (CharArray.full out_zero 2 (cons 48 (cons 0 nil)) : Assertion).
  - split_pures; try assumption; try lia.
    intros k Hk. unfold Znth. simpl. lia.
Qed.
