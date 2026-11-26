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
From SimpleC.EE.CAV.verify_20260712_1111386983_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

(* Helper: for non-negative d, Z.rem d 2 = Z.modulo d 2 *)
Lemma rem_eq_mod_nonneg : forall a b, 0 <= a -> 0 < b -> Z.rem a b = Z.modulo a b.
Proof.
  intros. apply Z.rem_mod_nonneg; auto.
Qed.

(* Connect Z.rem d 2 = 1 to Z.odd d = true for non-negative d *)
Lemma rem2_eq_1_implies_odd : forall d, 0 <= d -> Z.rem d 2 = 1 -> Z.odd d = true.
Proof.
  intros. apply Z.odd_spec. unfold Z.Odd.
  exists (d / 2).
  pose proof (Z.div_mod d 2 ltac:(lia)) as Hdivmod.
  pose proof (rem_eq_mod_nonneg d 2 H ltac:(lia)) as Hrem.
  rewrite Hrem in H0. rewrite H0 in Hdivmod. lia.
Qed.

(* Connect Z.rem d 2 <> 1 to Z.odd d = false for non-negative d *)
Lemma rem2_neq_1_implies_odd_false : forall d, 0 <= d -> Z.rem d 2 <> 1 -> Z.odd d = false.
Proof.
  intros.
  destruct (Z.odd d) eqn:Hodd; auto.
  exfalso. apply H0.
  apply Z.odd_spec in Hodd. unfold Z.Odd in Hodd.
  destruct Hodd as [k Hk].
  rewrite Hk.
  rewrite Z.add_rem with (a := 2*k) (b := 1) (n := 2) by lia.
  rewrite (Z.mul_comm 2 k).
  rewrite Z.rem_mul with (a := k) (b := 2) by lia.
  simpl. reflexivity.
Qed.

(* Helper: digits_state 0 prod 0 = 0 *)
Lemma digits_state_zero_has0 : forall prod,
  digits_state 0 prod 0 = 0.
Proof.
  intros. unfold digits_state, tail_odd_prod_fuel. reflexivity.
Qed.

(* Helper: digits_state 0 prod 1 = prod *)
Lemma digits_state_zero_has1 : forall prod,
  digits_state 0 prod 1 = prod.
Proof.
  intros. unfold digits_state, tail_odd_prod_fuel. reflexivity.
Qed.

(* Z.to_nat (Z.quot n 10) < Z.to_nat n for n > 0 *)
Lemma Z_to_nat_quot_lt : forall n, n > 0 -> (Z.to_nat (Z.quot n 10) < Z.to_nat n)%nat.
Proof.
  intros. apply (Z2Nat.inj_lt (Z.quot n 10) n).
  - apply Z.quot_pos; lia.
  - lia.
  - apply Z.quot_lt_upper_bound with (b := 10) (q := n); try lia.
    nia.
Qed.

(* Fuel irrelevance: when both fuels are >= Z.to_nat n, they produce the same result *)
Lemma tail_odd_prod_fuel_fuel_enough : forall f1 f2 n prod has,
  (f1 >= Z.to_nat n)%nat -> (f2 >= Z.to_nat n)%nat ->
  tail_odd_prod_fuel f1 n prod has = tail_odd_prod_fuel f2 n prod has.
Proof.
  induction f1; intros.
  - (* f1 = 0, so Z.to_nat n = 0, n <= 0 *)
    assert (Z.to_nat n = 0)%nat by lia.
    assert (n <= 0). {
      destruct (Z.le_gt_cases n 0); auto.
      exfalso. apply (Z2Nat.inj_lt 0 n ltac:(lia) ltac:(lia)) in H1.
      simpl in H1. rewrite H0 in H1. lia.
    }
    assert (Z.leb n 0 = true) by (apply Z.leb_le; lia).
    destruct f2; simpl; rewrite H1; reflexivity.
  - (* f1 = S f1' *)
    simpl.
    destruct (Z.leb n 0) eqn:Hleb.
    + (* n <= 0 *)
      assert (Z.to_nat n = 0)%nat. { destruct n; simpl; auto; try lia. }
      destruct f2; simpl; rewrite Hleb; reflexivity.
    + (* n > 0 *)
      destruct (Z.odd (Z.rem n 10)) eqn:Hodd.
      * (* odd digit case *)
        destruct f2 as [|f2']; try lia.
        simpl. rewrite Hleb. rewrite Hodd.
        apply IHf1.
        - (* f1' >= Z.to_nat (Z.quot n 10) *)
          pose proof (Z_to_nat_quot_lt n ltac:(apply Z.leb_gt in Hleb; lia)).
          lia.
        - (* f2' >= Z.to_nat (Z.quot n 10) *)
          pose proof (Z_to_nat_quot_lt n ltac:(apply Z.leb_gt in Hleb; lia)).
          lia.
      * (* even digit case *)
        destruct f2 as [|f2']; try lia.
        simpl. rewrite Hleb. rewrite Hodd.
        apply IHf1.
        - pose proof (Z_to_nat_quot_lt n ltac:(apply Z.leb_gt in Hleb; lia)).
          lia.
        - pose proof (Z_to_nat_quot_lt n ltac:(apply Z.leb_gt in Hleb; lia)).
          lia.
Qed.

(* Helper: when n > 0 and Z.rem n 10 is odd, digits_state recurses *)
Lemma digits_state_odd_step : forall n prod has,
  n > 0 -> Z.odd (Z.rem n 10) = true ->
  digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1.
Proof.
  intros. unfold digits_state.
  destruct (Z.to_nat n) eqn:Hfuel.
  { exfalso. symmetry in Hfuel. apply (Z2Nat.inj n 0 ltac:(lia) ltac:(lia)) in Hfuel. lia. }
  unfold tail_odd_prod_fuel at 1. fold tail_odd_prod_fuel.
  destruct (Z.leb n 0) eqn:Hleb.
  { apply Z.leb_le in Hleb. lia. }
  rewrite H0.
  (* LHS: tail_odd_prod_fuel n0 (Z.quot n 10) (prod * Z.rem n 10) 1 *)
  (* RHS: tail_odd_prod_fuel (Z.to_nat (Z.quot n 10)) (Z.quot n 10) (prod * Z.rem n 10) 1 *)
  apply tail_odd_prod_fuel_fuel_enough.
  - (* n0 >= Z.to_nat (Z.quot n 10) *)
    pose proof (Z_to_nat_quot_lt n H). rewrite Hfuel in H1. lia.
  - (* Z.to_nat (Z.quot n 10) >= Z.to_nat (Z.quot n 10) *)
    lia.
Qed.

(* Helper: when n > 0 and Z.rem n 10 is even, digits_state recurses *)
Lemma digits_state_even_step : forall n prod has,
  n > 0 -> Z.odd (Z.rem n 10) = false ->
  digits_state n prod has = digits_state (Z.quot n 10) prod has.
Proof.
  intros. unfold digits_state.
  destruct (Z.to_nat n) eqn:Hfuel.
  { exfalso. symmetry in Hfuel. apply (Z2Nat.inj n 0 ltac:(lia) ltac:(lia)) in Hfuel. lia. }
  unfold tail_odd_prod_fuel at 1. fold tail_odd_prod_fuel.
  destruct (Z.leb n 0) eqn:Hleb.
  { apply Z.leb_le in Hleb. lia. }
  rewrite H0.
  apply tail_odd_prod_fuel_fuel_enough.
  - pose proof (Z_to_nat_quot_lt n H). rewrite Hfuel in H1. lia.
  - lia.
Qed.

(* Key lemma: when has <> 0, tail_odd_prod_fuel fuel n prod has >= prod *)
Lemma tail_odd_prod_fuel_ge_prod_has_nonzero : forall fuel n prod has,
  has <> 0 -> 0 <= prod ->
  prod <= tail_odd_prod_fuel fuel n prod has.
Proof.
  induction fuel; intros; simpl.
  - destruct (Z.eqb has 0) eqn:Heq.
    + apply Z.eqb_eq in Heq. lia.
    + lia.
  - destruct (Z.leb n 0) eqn:Hleb.
    + destruct (Z.eqb has 0) eqn:Heq.
      * apply Z.eqb_eq in Heq. lia.
      * lia.
    + destruct (Z.odd (Z.rem n 10)) eqn:Hodd.
      * apply IHfuel; try lia.
        apply Z.mul_nonneg_nonneg; auto.
        pose proof (Z.rem_nonneg n 10). lia.
      * apply IHfuel; auto.
Qed.

(* Lemma: prod * d <= digits_state n (prod * d) 1 when n >= 0 *)
Lemma digits_state_ge_prod_d : forall n prod d,
  0 <= n -> 0 <= prod -> 0 <= d ->
  prod * d <= digits_state n (prod * d) 1.
Proof.
  intros. unfold digits_state.
  apply tail_odd_prod_fuel_ge_prod_has_nonzero; try lia.
  apply Z.mul_nonneg_nonneg; auto.
Qed.

(* For the odd digit case: prod * (n%10) <= digits_state n prod has *)
Lemma prod_d_le_digits_state_odd : forall n prod has,
  n > 0 -> 0 <= prod -> Z.odd (Z.rem n 10) = true ->
  prod * Z.rem n 10 <= digits_state n prod has.
Proof.
  intros.
  rewrite digits_state_odd_step with (n := n) (prod := prod) (has := has); auto.
  apply digits_state_ge_prod_d; try lia.
  - apply Z.quot_pos; lia.
  - pose proof (Z.rem_nonneg n 10). lia.
Qed.

(* safety_wit_12: prod * (n%10) fits in INT_MAX *)
Lemma proof_of_p131_digits_safety_wit_12 : p131_digits_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - (* prod * (n%10) <= INT_MAX *)
    dump_pre_spatial.
    assert (Hodd: Z.odd (Z.rem n 10) = true). {
      apply rem2_eq_1_implies_odd.
      - pose proof (Z.rem_nonneg n 10). lia.
      - exact H.
    }
    pose proof (prod_d_le_digits_state_odd n prod has ltac:(lia) ltac:(lia) Hodd).
    assert (digits_state n prod has = tail_odd_prod n_pre). {
      rewrite <- H1. unfold tail_odd_prod. reflexivity.
    }
    rewrite H4 in H3.
    lia.
  - (* INT_MIN <= prod*(n%10) *)
    dump_pre_spatial.
    pose proof (Z.rem_nonneg n 10). lia.
Qed.

(* entail_wit_2_1: loop invariant preservation (odd digit) *)
Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  - (* problem_131_pre n_pre *)
    dump_pre_spatial. exact H0.
  - (* digits_state n_pre 1 0 = digits_state (n/10) (prod*(n%10)) 1 *)
    dump_pre_spatial.
    assert (Hodd: Z.odd (Z.rem n 10) = true). {
      apply rem2_eq_1_implies_odd.
      - pose proof (Z.rem_nonneg n 10). lia.
      - exact H.
    }
    rewrite digits_state_odd_step with (n := n) (prod := prod) (has := has); auto.
    rewrite H2. reflexivity.
  - (* tail_odd_prod n_pre <= INT_MAX *)
    dump_pre_spatial. exact H3.
  - (* 0 <= n/10 *)
    dump_pre_spatial. apply Z.quot_pos; lia.
  - (* 0 <= prod*(n%10) *)
    dump_pre_spatial. apply Z.mul_nonneg_nonneg; auto. pose proof (Z.rem_nonneg n 10). lia.
  - (* prod*(n%10) <= INT_MAX *)
    dump_pre_spatial.
    assert (Hodd: Z.odd (Z.rem n 10) = true). {
      apply rem2_eq_1_implies_odd.
      - pose proof (Z.rem_nonneg n 10). lia.
      - exact H.
    }
    pose proof (prod_d_le_digits_state_odd n prod has ltac:(lia) ltac:(lia) Hodd).
    assert (digits_state n prod has = tail_odd_prod n_pre). {
      rewrite <- H2. unfold tail_odd_prod. reflexivity.
    }
    rewrite H5 in H4. lia.
  - (* 0 <= 1 *)
    dump_pre_spatial. lia.
  - (* 1 <= 1 *)
    dump_pre_spatial. lia.
Qed.

(* entail_wit_2_2: loop invariant preservation (even digit) *)
Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  - (* problem_131_pre n_pre *)
    dump_pre_spatial. exact H0.
  - (* digits_state n_pre 1 0 = digits_state (n/10) prod has *)
    dump_pre_spatial.
    assert (Heven: Z.odd (Z.rem n 10) = false). {
      apply rem2_neq_1_implies_odd_false.
      - pose proof (Z.rem_nonneg n 10). lia.
      - exact H.
    }
    rewrite digits_state_even_step with (n := n) (prod := prod) (has := has); auto.
    rewrite H2. reflexivity.
  - (* tail_odd_prod n_pre <= INT_MAX *)
    dump_pre_spatial. exact H3.
  - (* 0 <= n/10 *)
    dump_pre_spatial. apply Z.quot_pos; lia.
  - (* 0 <= prod *)
    dump_pre_spatial. lia.
  - (* prod <= INT_MAX *)
    dump_pre_spatial. lia.
  - (* 0 <= has *)
    dump_pre_spatial. lia.
  - (* has <= 1 *)
    dump_pre_spatial. lia.
Qed.

(* return_wit_1: return prod when has != 0 *)
Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  split_pures.
  - (* problem_131_spec n_pre prod *)
    dump_pre_spatial.
    unfold problem_131_spec.
    split.
    + (* n_pre > 0 *)
      unfold problem_131_pre in H0. exact H0.
    + (* prod = digits_state n_pre 1 0 *)
      assert (n = 0) by lia.
      assert (has = 1) by lia.
      subst n. subst has.
      rewrite digits_state_zero_has1.
      rewrite H2. reflexivity.
Qed.

(* return_wit_2: return 0 when has = 0 *)
Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  split_pures.
  - (* problem_131_spec n_pre 0 *)
    dump_pre_spatial.
    unfold problem_131_spec.
    split.
    + (* n_pre > 0 *)
      unfold problem_131_pre in H0. exact H0.
    + (* 0 = digits_state n_pre 1 0 *)
      assert (n = 0) by lia.
      subst n.
      rewrite digits_state_zero_has0.
      rewrite H2. reflexivity.
Qed.