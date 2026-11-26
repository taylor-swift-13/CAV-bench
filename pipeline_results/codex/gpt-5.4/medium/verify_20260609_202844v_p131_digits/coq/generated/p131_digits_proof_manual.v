Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260609_202844v_p131_digits Require Import p131_digits_goal.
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
  unfold p131_digits_safety_wit_12.
  unfold derivable1, andp, coq_prop.
  intros n_pre has prod n m H.
  repeat match type of H with
  | _ /\ _ => destruct H as [H ?]
  end.
  rename H0 into Hsp.
  assert (Hd_range : 0 <= Z.rem n 10 < 10).
  { apply Z.rem_bound_pos; lia. }
  assert (Hodd_bool : Z.odd (Z.rem n 10) = true).
  { rewrite (Z.rem_mod_nonneg (Z.rem n 10) 2) in H; try lia.
    rewrite Zmod_odd in H.
    destruct (Z.odd (Z.rem n 10)); lia. }
  assert (Henough_fuel :
    forall (fuel : nat) (n0 p0 h0 : Z),
      0 <= n0 ->
      (Z.to_nat n0 <= fuel)%nat ->
      tail_odd_prod_fuel fuel n0 p0 h0 = digits_state n0 p0 h0).
  {
    apply (well_founded_induction
      lt_wf
      (fun fuel =>
        forall n0 p0 h0,
          0 <= n0 ->
          (Z.to_nat n0 <= fuel)%nat ->
          tail_odd_prod_fuel fuel n0 p0 h0 = digits_state n0 p0 h0)).
    intros fuel IH n0 p0 h0 Hn0 Hfuel_le.
    unfold digits_state.
    destruct (Z.to_nat n0) as [|k] eqn:Hnat.
    - pose proof (Z2Nat.id n0 Hn0) as Hn_id.
      assert (n0 = 0) by lia.
      subst n0.
      destruct fuel; simpl; reflexivity.
    - destruct fuel as [|fuel'].
      { lia. }
      simpl in Hfuel_le.
      simpl.
      assert (Hleb0 : Z.leb n0 0 = false) by (apply Z.leb_gt; lia).
      rewrite Hleb0.
      destruct (Z.odd (Z.rem n0 10)) eqn:Hodd0.
      + transitivity (digits_state (n0 ÷ 10) (p0 * Z.rem n0 10) 1).
        * apply IH.
          { lia. }
          { apply Z.quot_pos; lia. }
          { assert (Hltz : 0 <= n0 ÷ 10 < n0).
            { split.
              { apply Z.quot_pos; lia. }
              { apply Z.quot_lt; lia. } }
            assert (Hlt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
            { apply Z2Nat.inj_lt; lia. }
            lia.
          }
        * symmetry.
          apply IH.
          { lia. }
          { apply Z.quot_pos; lia. }
          { assert (Hltz : 0 <= n0 ÷ 10 < n0).
            { split.
              { apply Z.quot_pos; lia. }
              { apply Z.quot_lt; lia. } }
            assert (Hlt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
            { apply Z2Nat.inj_lt; lia. }
            lia.
          }
      + transitivity (digits_state (n0 ÷ 10) p0 h0).
        * apply IH.
          { lia. }
          { apply Z.quot_pos; lia. }
          { assert (Hltz : 0 <= n0 ÷ 10 < n0).
            { split.
              { apply Z.quot_pos; lia. }
              { apply Z.quot_lt; lia. } }
            assert (Hlt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
            { apply Z2Nat.inj_lt; lia. }
            lia.
          }
        * symmetry.
          apply IH.
          { lia. }
          { apply Z.quot_pos; lia. }
          { assert (Hltz : 0 <= n0 ÷ 10 < n0).
            { split.
              { apply Z.quot_pos; lia. }
              { apply Z.quot_lt; lia. } }
            assert (Hlt : (Z.to_nat (n0 ÷ 10) < Z.to_nat n0)%nat).
            { apply Z2Nat.inj_lt; lia. }
            lia.
          }
  }
  assert (Hstep :
    digits_state n prod has =
    digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
  {
    unfold digits_state.
    destruct (Z.to_nat n) as [|fuel] eqn:Hfuel.
    {
      pose proof (Z2Nat.id n H8) as Hn_id.
      lia.
    }
    simpl.
    assert (Hleb : Z.leb n 0 = false) by (apply Z.leb_gt; lia).
    rewrite Hleb.
    rewrite Hodd_bool.
    apply Henough_fuel.
    { apply Z.quot_pos; lia. }
    { assert (Hltz : 0 <= n ÷ 10 < n).
      { split.
        { apply Z.quot_pos; lia. }
        { apply Z.quot_lt; lia. } }
      assert (Hlt : (Z.to_nat (n ÷ 10) < Z.to_nat n)%nat).
      { apply Z2Nat.inj_lt; lia. }
      lia.
    }
  }
  assert (Hdigits_ge :
    forall fuel n0 p0,
      0 <= n0 ->
      0 <= p0 ->
      p0 <= tail_odd_prod_fuel fuel n0 p0 1).
  {
    induction fuel as [|fuel IH]; intros n0 p0 Hn0 Hp0; simpl.
    - lia.
    - destruct (Z.leb n0 0) eqn:Hle.
      + lia.
      + destruct (Z.odd (Z.rem n0 10)) eqn:Hodd0.
        * assert (Hrem_range : 0 <= Z.rem n0 10 < 10).
          { apply Z.rem_bound_pos; lia. }
          assert (1 <= Z.rem n0 10).
          {
            apply Z.odd_spec in Hodd0.
            unfold Z.Odd in Hodd0.
            destruct Hodd0 as [k Hk].
            lia.
          }
          eapply Z.le_trans with (m := p0 * Z.rem n0 10).
          { nia. }
          apply IH.
          { apply Z.quot_pos; lia. }
          { nia. }
        * apply IH.
          { apply Z.quot_pos; lia. }
          { lia. }
  }
  assert (Hcur :
    prod * Z.rem n 10 <= digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
  {
    unfold digits_state.
    apply Hdigits_ge.
    { apply Z.quot_pos; lia. }
    { nia. }
  }
  split.
  - eapply Z.le_trans.
    { exact Hcur. }
    { rewrite <- Hstep. exact H2. }
  - nia.
Qed.

Lemma proof_of_p131_digits_entail_wit_1 : p131_digits_entail_wit_1.
Proof.
  unfold p131_digits_entail_wit_1.
  unfold derivable1, andp, coq_prop.
  unfold digits_state, tail_odd_prod.
  intros n_pre m H.
  cbn in H.
  destruct H as [[[[[Hnz Hpre] Hlo] Hhi] Htail] Hemp].
  cbn in Hnz, Hpre, Hlo, Hhi, Htail.
  repeat split; try lia; try exact Hpre; try exact Htail; try exact Hemp; reflexivity.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  unfold p131_digits_entail_wit_2_1.
  unfold derivable1, andp, coq_prop.
  intros n_pre has prod n m H.
  repeat match type of H with
  | _ /\ _ => destruct H as [H ?]
  end.
  assert (Hd_range : 0 <= Z.rem n 10 < 10).
  { apply Z.rem_bound_pos; lia. }
  assert (Hodd_bool : Z.odd (Z.rem n 10) = true).
  { rewrite (Z.rem_mod_nonneg (Z.rem n 10) 2) in H; try lia.
    rewrite Zmod_odd in H.
    destruct (Z.odd (Z.rem n 10)); lia. }
  assert (Hstep :
    digits_state n prod has =
    digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
  {
    unfold digits_state.
    destruct (Z.to_nat n) as [|fuel] eqn:Hfuel.
    {
      pose proof (Z2Nat.id n) as Hn_id.
      lia.
    }
    simpl.
    assert (Z.leb n 0 = false) by (apply Z.leb_gt; lia).
    rewrite H0.
    rewrite Hodd_bool.
    reflexivity.
  }
  repeat split; try lia; try exact H1.
  - eapply Z.le_trans.
    2: { rewrite <- Hstep. exact H8. }
    assert (Hdigits_ge :
      forall fuel n0 p0,
        0 <= n0 ->
        0 <= p0 ->
        p0 <= tail_odd_prod_fuel fuel n0 p0 1).
    {
      induction fuel as [|fuel IH]; intros n0 p0 Hn0 Hp0; simpl.
      - lia.
      - destruct (Z.leb n0 0) eqn:Hle.
        + lia.
        + destruct (Z.odd (Z.rem n0 10)) eqn:Hodd0.
          * assert (Hrem_range : 0 <= Z.rem n0 10 < 10).
            { apply Z.rem_bound_pos; lia. }
            assert (1 <= Z.rem n0 10).
            {
              apply Z.odd_spec in Hodd0.
              unfold Z.Odd in Hodd0.
              destruct Hodd0 as [k Hk].
              lia.
            }
            eapply Z.le_trans.
            { nia. }
            apply IH.
            { apply Z.quot_pos; lia. }
            { nia. }
          * apply IH.
            { apply Z.quot_pos; lia. }
            { lia. }
    }
    unfold digits_state.
    apply Hdigits_ge.
    { apply Z.quot_pos; lia. }
    { nia. }
  - rewrite <- Hstep. exact H8.
  - rewrite <- Hstep. exact H9.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  unfold p131_digits_entail_wit_2_2.
  unfold derivable1, andp, coq_prop.
  intros n_pre has prod n m H.
  repeat match type of H with
  | _ /\ _ => destruct H as [H ?]
  end.
  assert (Heven_bool : Z.odd (Z.rem n 10) = false).
  {
    destruct (Z.odd (Z.rem n 10)) eqn:Hodd; auto.
    rewrite Zrem_odd in H.
    assert (0 <= Z.rem n 10) by (apply Z.rem_nonneg; lia).
    rewrite Hodd in H.
    lia.
  }
  assert (Hstep :
    digits_state n prod has =
    digits_state (n ÷ 10) prod has).
  {
    unfold digits_state.
    assert (Z.leb n 0 = false) by (apply Z.leb_gt; lia).
    rewrite H0.
    rewrite Heven_bool.
    reflexivity.
  }
  repeat split; try lia; try exact H1; try exact H6; try exact H7.
  - rewrite <- Hstep. exact H8.
  - rewrite <- Hstep. exact H9.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  unfold p131_digits_return_wit_1.
  unfold derivable1, andp, coq_prop.
  unfold problem_131_spec, problem_131_pre.
  intros n_pre has prod n m H.
  repeat match type of H with
  | _ /\ _ => destruct H as [H ?]
  end.
  split.
  - split.
    { exact H1. }
    { assert (n = 0) by lia.
      assert (has = 1) by lia.
      subst.
      unfold digits_state in H9.
      simpl in H9.
      exact H9.
    }
  - exact H10.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  unfold p131_digits_return_wit_2.
  unfold derivable1, andp, coq_prop.
  unfold problem_131_spec, problem_131_pre.
  intros n_pre has prod n m H.
  repeat match type of H with
  | _ /\ _ => destruct H as [H ?]
  end.
  split.
  - split.
    { exact H2. }
    { assert (n = 0) by lia.
      subst.
      unfold digits_state in H10.
      simpl in H10.
      symmetry.
      exact H10.
    }
  - exact H11.
Qed.
