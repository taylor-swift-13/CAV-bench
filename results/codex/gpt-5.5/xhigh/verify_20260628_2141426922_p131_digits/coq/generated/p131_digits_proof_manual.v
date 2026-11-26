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
From SimpleC.EE.CAV.verify_20260628_2141426922_p131_digits Require Import p131_digits_goal.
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
  pose proof (Z.rem_bound_pos n 10 ltac:(lia) ltac:(lia)) as Hrem.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_p131_digits_entail_wit_3 : p131_digits_entail_wit_3.
Proof.
  pre_process.
  assert (Hfuel : forall fuel n0 prod0 has0,
    (Z.to_nat n0 <= fuel)%nat ->
    tail_odd_prod_fuel fuel n0 prod0 has0 = digits_state n0 prod0 has0).
  {
    induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros n0 prod0 has0 Hle.
    unfold digits_state.
    destruct fuel as [| fuel'].
    - replace (Z.to_nat n0) with O by lia.
      reflexivity.
    - destruct (Z.leb_spec n0 0) as [Hnle | Hnpos].
      + replace (Z.to_nat n0) with O by (symmetry; apply Coqlib.Z_to_nat_neg; lia).
        simpl.
        replace (Z.leb n0 0) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        reflexivity.
      + assert (Hq_nonneg : 0 <= n0 ÷ 10) by (apply Z.quot_pos; lia).
        assert (Hq_lt : n0 ÷ 10 < n0) by (apply Z.quot_lt; lia).
        assert (Hq_nat_lt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
        { apply Z2Nat.inj_lt; lia. }
        destruct (Z.to_nat n0) as [| n_nat'] eqn:Hn_nat.
        { pose proof (proj1 (Z2Nat.inj_lt 0 n0 ltac:(lia) ltac:(lia)) Hnpos) as Hnatpos.
          simpl in Hnatpos.
          lia. }
        assert (Hfuel' : (Z.to_nat (n0 ÷ 10) <= fuel')%nat) by lia.
        assert (Hn_nat' : (Z.to_nat (n0 ÷ 10) <= n_nat')%nat) by lia.
        simpl.
        replace (Z.leb n0 0) with false by (symmetry; apply Z.leb_gt; lia).
        simpl.
        replace (Z.leb n0 0) with false by (symmetry; apply Z.leb_gt; lia).
        destruct (Z.odd (Z.rem n0 10)).
        * rewrite (IH fuel' (Nat.lt_succ_diag_r fuel') (n0 ÷ 10) (prod0 * Z.rem n0 10) 1 Hfuel').
          rewrite (IH n_nat' ltac:(lia) (n0 ÷ 10) (prod0 * Z.rem n0 10) 1 Hn_nat').
          reflexivity.
        * rewrite (IH fuel' (Nat.lt_succ_diag_r fuel') (n0 ÷ 10) prod0 has0 Hfuel').
          rewrite (IH n_nat' ltac:(lia) (n0 ÷ 10) prod0 has0 Hn_nat').
          reflexivity.
  }
  assert (Hodd_bool : Z.odd d = true).
  {
    assert (Hcases : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                     d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | [Hcase |
      [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]]]]]]];
      rewrite Hcase in H; rewrite Hcase; cbv in H |- *; try reflexivity; congruence.
  }
  assert (Hstep : digits_state (n ÷ 10) (prod * d) 1 = digits_state n prod has).
  {
    assert (Hq_nonneg : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
    assert (Hq_lt : n ÷ 10 < n) by (apply Z.quot_lt; lia).
    unfold digits_state at 2.
    destruct (Z.to_nat n) as [| n_nat'] eqn:Hn_nat.
    { pose proof (proj1 (Z2Nat.inj_lt 0 n ltac:(lia) ltac:(lia)) ltac:(lia)) as Hnatpos.
      simpl in Hnatpos.
      lia. }
    assert (Hq_nat' : (Z.to_nat (n ÷ 10) <= n_nat')%nat).
    {
      pose proof (proj1 (Z2Nat.inj_lt (n ÷ 10) n ltac:(lia) ltac:(lia)) Hq_lt) as Hlt.
      rewrite Hn_nat in Hlt.
      lia.
    }
    simpl.
    replace (Z.leb n 0) with false by (symmetry; apply Z.leb_gt; lia).
    match goal with Hd : d = Z.rem n 10 |- _ => rewrite <- Hd end.
    rewrite Hodd_bool.
    rewrite (Hfuel n_nat' (n ÷ 10) (prod * d) 1 Hq_nat').
    reflexivity.
  }
  assert (Hacc_bound : prod * d <= digits_state (n ÷ 10) (prod * d) 1).
  {
    assert (Hlower : forall fuel n0 acc,
      0 <= n0 ->
      1 <= acc ->
      acc <= tail_odd_prod_fuel fuel n0 acc 1).
    {
      induction fuel as [| fuel' IH]; intros n0 acc Hn_nonneg Hacc.
      - simpl. lia.
      - simpl.
        destruct (Z.leb_spec n0 0) as [Hnle | Hnpos].
        + replace (Z.leb n0 0) with true by (symmetry; apply Z.leb_le; lia).
          simpl. lia.
        + replace (Z.leb n0 0) with false by (symmetry; apply Z.leb_gt; lia).
          pose proof (Z.rem_bound_pos n0 10 ltac:(lia) ltac:(lia)) as Hrem.
          pose proof (Z.quot_pos n0 10 ltac:(lia) ltac:(lia)) as Hq_nonneg.
          destruct (Z.odd (Z.rem n0 10)) eqn:Hodd.
          * assert (1 <= Z.rem n0 10).
            {
              assert (Hcases : Z.rem n0 10 = 0 \/ Z.rem n0 10 = 1 \/
                               Z.rem n0 10 = 2 \/ Z.rem n0 10 = 3 \/
                               Z.rem n0 10 = 4 \/ Z.rem n0 10 = 5 \/
                               Z.rem n0 10 = 6 \/ Z.rem n0 10 = 7 \/
                               Z.rem n0 10 = 8 \/ Z.rem n0 10 = 9) by lia.
              destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | [Hcase |
                [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]]]]]]];
                rewrite Hcase in Hodd; cbv in Hodd; try discriminate; lia.
            }
            pose proof (IH (n0 ÷ 10) (acc * Z.rem n0 10) Hq_nonneg ltac:(nia)).
            nia.
          * pose proof (IH (n0 ÷ 10) acc Hq_nonneg Hacc).
            lia.
    }
    assert (1 <= d).
    {
      assert (Hcases : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                       d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
      destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | [Hcase |
        [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]]]]]]];
        rewrite Hcase in H; cbv in H; try discriminate; lia.
    }
    unfold digits_state.
    apply Hlower.
    - apply Z.quot_pos; lia.
    - nia.
  }
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + etransitivity; [exact Hacc_bound |].
      rewrite Hstep.
      rewrite H13.
      unfold digits_state, tail_odd_prod in *.
      exact H3.
Qed. 

Lemma proof_of_p131_digits_entail_wit_4_1 : p131_digits_entail_wit_4_1.
Proof.
  pre_process.
  assert (1 <= d).
  {
    assert (Hcases : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                     d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | [Hcase |
      [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]]]]]]];
      rewrite Hcase in H7; cbv in H7; try discriminate; lia.
  }
  pose proof (Z.quot_pos n 10 ltac:(lia) ltac:(lia)).
  pose proof (Z.quot_lt n 10 ltac:(lia) ltac:(lia)).
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption; nia.
Qed. 

Lemma proof_of_p131_digits_entail_wit_4_2 : p131_digits_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hfuel : forall fuel n0 prod0 has0,
    (Z.to_nat n0 <= fuel)%nat ->
    tail_odd_prod_fuel fuel n0 prod0 has0 = digits_state n0 prod0 has0).
  {
    induction fuel as [fuel IH] using (well_founded_induction lt_wf).
    intros n0 prod0 has0 Hle.
    unfold digits_state.
    destruct fuel as [| fuel'].
    - replace (Z.to_nat n0) with O by lia.
      reflexivity.
    - destruct (Z.leb_spec n0 0) as [Hnle | Hnpos].
      + replace (Z.to_nat n0) with O by (symmetry; apply Coqlib.Z_to_nat_neg; lia).
        simpl.
        replace (Z.leb n0 0) with true by (symmetry; apply Z.leb_le; lia).
        simpl.
        reflexivity.
      + assert (Hq_nonneg : 0 <= n0 ÷ 10) by (apply Z.quot_pos; lia).
        assert (Hq_lt : n0 ÷ 10 < n0) by (apply Z.quot_lt; lia).
        assert (Hq_nat_lt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
        { apply Z2Nat.inj_lt; lia. }
        destruct (Z.to_nat n0) as [| n_nat'] eqn:Hn_nat.
        { pose proof (proj1 (Z2Nat.inj_lt 0 n0 ltac:(lia) ltac:(lia)) Hnpos) as Hnatpos.
          simpl in Hnatpos.
          lia. }
        assert (Hfuel' : (Z.to_nat (n0 ÷ 10) <= fuel')%nat) by lia.
        assert (Hn_nat' : (Z.to_nat (n0 ÷ 10) <= n_nat')%nat) by lia.
        simpl.
        replace (Z.leb n0 0) with false by (symmetry; apply Z.leb_gt; lia).
        simpl.
        replace (Z.leb n0 0) with false by (symmetry; apply Z.leb_gt; lia).
        destruct (Z.odd (Z.rem n0 10)).
        * rewrite (IH fuel' (Nat.lt_succ_diag_r fuel') (n0 ÷ 10) (prod0 * Z.rem n0 10) 1 Hfuel').
          rewrite (IH n_nat' ltac:(lia) (n0 ÷ 10) (prod0 * Z.rem n0 10) 1 Hn_nat').
          reflexivity.
        * rewrite (IH fuel' (Nat.lt_succ_diag_r fuel') (n0 ÷ 10) prod0 has0 Hfuel').
          rewrite (IH n_nat' ltac:(lia) (n0 ÷ 10) prod0 has0 Hn_nat').
          reflexivity.
  }
  assert (Heven_bool : Z.odd d = false).
  {
    assert (Hcases : d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
                     d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) by lia.
    destruct Hcases as [Hcase | [Hcase | [Hcase | [Hcase | [Hcase |
      [Hcase | [Hcase | [Hcase | [Hcase | Hcase]]]]]]]]];
      rewrite Hcase in H; rewrite Hcase; cbv in H |- *; try reflexivity; congruence.
  }
  assert (Hstep : digits_state (n ÷ 10) prod has = digits_state n prod has).
  {
    assert (Hq_nonneg : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
    assert (Hq_lt : n ÷ 10 < n) by (apply Z.quot_lt; lia).
    unfold digits_state at 2.
    destruct (Z.to_nat n) as [| n_nat'] eqn:Hn_nat.
    { pose proof (proj1 (Z2Nat.inj_lt 0 n ltac:(lia) ltac:(lia)) ltac:(lia)) as Hnatpos.
      simpl in Hnatpos.
      lia. }
    assert (Hq_nat' : (Z.to_nat (n ÷ 10) <= n_nat')%nat).
    {
      pose proof (proj1 (Z2Nat.inj_lt (n ÷ 10) n ltac:(lia) ltac:(lia)) Hq_lt) as Hlt.
      rewrite Hn_nat in Hlt.
      lia.
    }
    simpl.
    replace (Z.leb n 0) with false by (symmetry; apply Z.leb_gt; lia).
    match goal with Hd : d = Z.rem n 10 |- _ => rewrite <- Hd end.
    rewrite Heven_bool.
    rewrite (Hfuel n_nat' (n ÷ 10) prod has Hq_nat').
    reflexivity.
  }
  pose proof (Z.quot_pos n 10 ltac:(lia) ltac:(lia)).
  pose proof (Z.quot_lt n 10 ltac:(lia) ltac:(lia)).
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_p131_digits_entail_wit_7 : p131_digits_entail_wit_7.
Proof.
  pre_process.
  assert (has = 1) by lia.
  subst has.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_131_spec, problem_131_pre in *.
    split; [lia |].
    subst n.
    unfold digits_state in H8.
    simpl in H8.
    exact H8.
Qed. 

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  subst has.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_131_spec, problem_131_pre in *.
    split; [lia |].
    subst n.
    unfold digits_state in H8.
    simpl in H8.
    exact H8.
Qed. 
