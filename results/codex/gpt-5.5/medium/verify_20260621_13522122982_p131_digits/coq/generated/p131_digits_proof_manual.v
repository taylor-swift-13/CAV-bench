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
From SimpleC.EE.CAV.verify_20260621_13522122982_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

Lemma proof_of_p131_digits_safety_wit_12 : p131_digits_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_p131_digits_entail_wit_2 : p131_digits_entail_wit_2.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  assert (Hfuel_enough : forall k fuel x p h,
    (Z.to_nat x <= k)%nat -> (k <= fuel)%nat ->
    tail_odd_prod_fuel fuel x p h = tail_odd_prod_fuel (Z.to_nat x) x p h).
  {
    induction k as [k IH] using lt_wf_ind; intros fuel x p h Hxk Hkf.
    destruct k as [|k].
    - assert (Htox0 : Z.to_nat x = O) by lia.
      assert (x <= 0) by lia.
      destruct fuel; simpl; rewrite ?Htox0; simpl.
      + reflexivity.
      + replace (Z.leb x 0) with true by (symmetry; apply Z.leb_le; lia).
        destruct (Z.eqb h 0); reflexivity.
    - destruct fuel as [|fuel]; [lia|].
      destruct (Z.leb x 0) eqn:Hxle.
      + apply Z.leb_le in Hxle.
        assert (Htox0 : Z.to_nat x = O) by lia.
        simpl. rewrite Htox0. simpl.
        replace (Z.leb x 0) with true by (symmetry; apply Z.leb_le; lia).
        destruct (Z.eqb h 0); reflexivity.
      + apply Z.leb_gt in Hxle.
        destruct (Z.to_nat x) as [|kx] eqn:Htox; [lia|].
        simpl.
        replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
        assert (Hq_nonneg : 0 <= x ÷ 10) by (apply Z.quot_pos; lia).
        assert (Hq_lt : x ÷ 10 < x) by (apply (Z.quot_lt_upper_bound x 10 x); lia).
        assert (Hq_to_nat_lt : (Z.to_nat (x ÷ 10) < Z.to_nat x)%nat) by (apply Z2Nat.inj_lt; lia).
        assert (Hq_idx : (Z.to_nat (x ÷ 10) < S k)%nat) by lia.
        assert (Hq_fuel : (Z.to_nat (x ÷ 10) <= fuel)%nat) by lia.
        assert (Hq_kx : (Z.to_nat (x ÷ 10) <= kx)%nat) by lia.
        destruct (Z.odd (Z.rem x 10));
          rewrite (IH (Z.to_nat (x ÷ 10)) Hq_idx fuel (x ÷ 10)); try lia;
          symmetry; apply IH with (m := Z.to_nat (x ÷ 10)); try lia.
  }
  assert (Hprod_lower : forall fuel x p h,
    0 <= x -> 1 <= p -> h = 1 -> p <= tail_odd_prod_fuel fuel x p h).
  {
    induction fuel as [|fuel IH]; intros x p h Hx Hp Hh.
    - simpl. rewrite Hh. simpl. lia.
    - simpl.
      destruct (Z.leb x 0) eqn:Hxle.
      + rewrite Hh. simpl. lia.
      + apply Z.leb_gt in Hxle.
        destruct (Z.odd (Z.rem x 10)) eqn:Hodd.
        * assert (Hodd_prop : Z.Odd (Z.rem x 10)) by (apply Z.odd_spec; exact Hodd).
          destruct Hodd_prop as [k Hk].
          pose proof (Z.rem_bound_pos x 10 ltac:(lia) ltac:(lia)) as Hd.
          assert (Hdpos : 1 <= Z.rem x 10) by lia.
          transitivity (p * Z.rem x 10).
          -- nia.
          -- apply IH.
             { apply Z.quot_pos; lia. }
             { nia. }
             { reflexivity. }
        * apply IH; try lia.
          apply Z.quot_pos; lia.
  }
  assert (Hstep : digits_state n prod has = digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
  {
    unfold digits_state at 1.
    destruct (Z.to_nat n) as [|fuel] eqn:Hfuel; [lia|].
    simpl.
    replace (Z.leb n 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.odd (Z.rem n 10)) with true.
    - unfold digits_state.
      apply Hfuel_enough with (k := Z.to_nat (n ÷ 10)); try lia.
      assert (Hq_nonneg : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
      assert (Hq_lt : n ÷ 10 < n) by (apply (Z.quot_lt_upper_bound n 10 n); lia).
      assert (Hq_to_nat_lt : (Z.to_nat (n ÷ 10) < Z.to_nat n)%nat) by (apply Z2Nat.inj_lt; lia).
      lia.
    - symmetry. apply Z.odd_spec.
      exists ((Z.rem n 10) ÷ 2).
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr.
      pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hdig.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar.
      lia.
  }
  assert (Hprod_le : prod * Z.rem n 10 <= 2147483647).
  {
    change (digits_state n_pre 1 0 <= 2147483647) in H4.
    rewrite H11 in H4.
    rewrite Hstep in H4.
    pose proof (Hprod_lower (Z.to_nat (n ÷ 10)) (n ÷ 10) (prod * Z.rem n 10) 1) as Hlower.
    unfold digits_state in H4.
    assert (0 <= n ÷ 10) by (apply Z.quot_pos; lia).
    assert (1 <= Z.rem n 10).
    {
      pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hd.
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr_digit.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar_digit.
      lia.
    }
    specialize (Hlower ltac:(lia) ltac:(nia) ltac:(reflexivity)).
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    + pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hd.
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr_digit.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar_digit.
      lia.
    + pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hd.
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr_digit.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar_digit.
      lia.
    + pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hd.
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr_digit.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar_digit.
      lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_3 : p131_digits_entail_wit_3.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  assert (Hfuel_enough : forall k fuel x p h,
    (Z.to_nat x <= k)%nat -> (k <= fuel)%nat ->
    tail_odd_prod_fuel fuel x p h = tail_odd_prod_fuel (Z.to_nat x) x p h).
  {
    induction k as [k IH] using lt_wf_ind; intros fuel x p h Hxk Hkf.
    destruct k as [|k].
    - assert (Htox0 : Z.to_nat x = O) by lia.
      assert (x <= 0) by lia.
      destruct fuel; simpl; rewrite ?Htox0; simpl.
      + reflexivity.
      + replace (Z.leb x 0) with true by (symmetry; apply Z.leb_le; lia).
        destruct (Z.eqb h 0); reflexivity.
    - destruct fuel as [|fuel]; [lia|].
      destruct (Z.leb x 0) eqn:Hxle.
      + apply Z.leb_le in Hxle.
        assert (Htox0 : Z.to_nat x = O) by lia.
        simpl. rewrite Htox0. simpl.
        replace (Z.leb x 0) with true by (symmetry; apply Z.leb_le; lia).
        destruct (Z.eqb h 0); reflexivity.
      + apply Z.leb_gt in Hxle.
        destruct (Z.to_nat x) as [|kx] eqn:Htox; [lia|].
        simpl.
        replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
        assert (Hq_nonneg : 0 <= x ÷ 10) by (apply Z.quot_pos; lia).
        assert (Hq_lt : x ÷ 10 < x) by (apply (Z.quot_lt_upper_bound x 10 x); lia).
        assert (Hq_to_nat_lt : (Z.to_nat (x ÷ 10) < Z.to_nat x)%nat) by (apply Z2Nat.inj_lt; lia).
        assert (Hq_idx : (Z.to_nat (x ÷ 10) < S k)%nat) by lia.
        assert (Hq_fuel : (Z.to_nat (x ÷ 10) <= fuel)%nat) by lia.
        assert (Hq_kx : (Z.to_nat (x ÷ 10) <= kx)%nat) by lia.
        destruct (Z.odd (Z.rem x 10));
          rewrite (IH (Z.to_nat (x ÷ 10)) Hq_idx fuel (x ÷ 10)); try lia;
          symmetry; apply IH with (m := Z.to_nat (x ÷ 10)); try lia.
  }
  assert (Hstep : digits_state n prod has = digits_state (n ÷ 10) prod has).
  {
    unfold digits_state at 1.
    destruct (Z.to_nat n) as [|fuel] eqn:Hfuel; [lia|].
    simpl.
    replace (Z.leb n 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.odd (Z.rem n 10)) with false.
    - unfold digits_state.
      apply Hfuel_enough with (k := Z.to_nat (n ÷ 10)); try lia.
      assert (Hq_nonneg : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
      assert (Hq_lt : n ÷ 10 < n) by (apply (Z.quot_lt_upper_bound n 10 n); lia).
      assert (Hq_to_nat_lt : (Z.to_nat (n ÷ 10) < Z.to_nat n)%nat) by (apply Z2Nat.inj_lt; lia).
      lia.
    - destruct (Z.odd (Z.rem n 10)) eqn:Hodd; [|reflexivity].
      apply Z.odd_spec in Hodd.
      destruct Hodd as [k Hk].
      pose proof (Z.quot_rem (Z.rem n 10) 2 ltac:(lia)) as Hqr.
      pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hdig.
      pose proof (Z.rem_bound_pos (Z.rem n 10) 2 ltac:(lia) ltac:(lia)) as Hpar.
      lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    + pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)); lia.
    + pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)); lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_4_1 : p131_digits_entail_wit_4_1.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    + apply Z.quot_pos; lia.
    + apply (Z.quot_le_upper_bound n 10 n_pre); lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_4_2 : p131_digits_entail_wit_4_2.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    + apply Z.quot_pos; lia.
    + apply (Z.quot_le_upper_bound n 10 n_pre); lia.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (n = 0) by lia.
    assert (has = 1) by lia.
    subst n has.
    unfold problem_131_spec.
    split; [lia|].
    rewrite H11.
    unfold digits_state.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  unfold problem_131_pre in *.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    assert (n = 0) by lia.
    subst n has.
    unfold problem_131_spec.
    split; [lia|].
    rewrite H11.
    unfold digits_state.
    simpl.
    reflexivity.
Qed.
