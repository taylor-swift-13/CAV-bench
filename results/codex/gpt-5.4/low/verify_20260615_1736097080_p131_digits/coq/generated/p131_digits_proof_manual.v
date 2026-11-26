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
From SimpleC.EE.CAV.verify_20260615_1736097080_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

Lemma tail_odd_prod_fuel_ge_digits_state :
  forall fuel n prod has,
    0 <= n ->
    (Z.to_nat n <= fuel)%nat ->
    tail_odd_prod_fuel fuel n prod has = digits_state n prod has.
Proof.
  intros fuel n.
  remember (Z.to_nat n) as k eqn:Hk.
  revert fuel n Hk.
  induction k as [|k IH]; intros fuel n Hk prod has Hn Hfuel.
  - symmetry in Hk.
    assert (Z.of_nat (Z.to_nat n) = 0) as Hz by now rewrite Hk.
    rewrite Z2Nat.id in Hz by lia.
    subst n.
    unfold digits_state.
    destruct fuel; reflexivity.
  - assert (Hnpos : n > 0).
    {
      symmetry in Hk.
      assert (n = Z.of_nat (S k)) by (rewrite <- Hk; rewrite Z2Nat.id by lia; reflexivity).
      lia.
    }
    destruct fuel as [|fuel']; [lia|].
    unfold digits_state.
    simpl.
    destruct (Z.leb n 0) eqn:Hleb.
    + apply Z.leb_le in Hleb. lia.
    + destruct (Z.odd (n mod 10)) eqn:Hodd.
      * rewrite Hodd.
        f_equal.
        apply IH with (n := n / 10).
        -- rewrite Z2Nat.inj_succ in Hk by lia.
           rewrite <- Hk.
           apply Z2Nat.inj_iff in Hnpos.
           2: apply Z.div_pos; lia.
           2: lia.
           assert (Hdivlt : n / 10 < n) by (apply Z.div_lt_upper_bound; lia).
           lia.
        -- apply Z.div_pos; lia.
        -- apply Nat.le_trans with (m := k).
           ++ apply Z2Nat.inj_le.
              ** apply Z.div_pos; lia.
              ** lia.
              ** assert (Hdivlt : n / 10 < n) by (apply Z.div_lt_upper_bound; lia).
                 lia.
           ++ lia.
      * rewrite Hodd.
        f_equal.
        apply IH with (n := n / 10).
        -- rewrite Z2Nat.inj_succ in Hk by lia.
           rewrite <- Hk.
           apply Z2Nat.inj_iff in Hnpos.
           2: apply Z.div_pos; lia.
           2: lia.
           assert (Hdivlt : n / 10 < n) by (apply Z.div_lt_upper_bound; lia).
           lia.
        -- apply Z.div_pos; lia.
        -- apply Nat.le_trans with (m := k).
           ++ apply Z2Nat.inj_le.
              ** apply Z.div_pos; lia.
              ** lia.
              ** assert (Hdivlt : n / 10 < n) by (apply Z.div_lt_upper_bound; lia).
                 lia.
           ++ lia.
Qed.

Lemma digits_state_step_odd :
  forall n prod has,
    0 < n ->
    ((n mod 10) mod 2 = 1) ->
    digits_state n prod has = digits_state (n / 10) (prod * (n mod 10)) 1.
Proof.
  intros n prod has Hn Hodd2.
  unfold digits_state at 1.
  rewrite (tail_odd_prod_fuel_ge_digits_state (Z.to_nat n) n prod has) by lia.
  unfold digits_state.
  destruct has; simpl.
  all: rewrite Z.leb_gt by lia.
  all: assert (Hodd : Z.odd (n mod 10) = true).
  all: {
    destruct (Z.odd (n mod 10)) eqn:Hzodd; [reflexivity|].
    rewrite Zmod_odd in Hodd2.
    rewrite Hzodd in Hodd2.
    lia.
  }
  all: rewrite Hodd.
  all: apply tail_odd_prod_fuel_ge_digits_state.
  all: [apply Z.div_pos; lia|].
  all: apply Nat.le_refl.
Qed.

Lemma digits_state_step_even :
  forall n prod has,
    0 < n ->
    ((n mod 10) mod 2 <> 1) ->
    digits_state n prod has = digits_state (n / 10) prod has.
Proof.
  intros n prod has Hn Heven.
  unfold digits_state at 1.
  rewrite (tail_odd_prod_fuel_ge_digits_state (Z.to_nat n) n prod has) by lia.
  unfold digits_state.
  destruct has; simpl.
  all: rewrite Z.leb_gt by lia.
  all: assert (Hodd : Z.odd (n mod 10) = false).
  all: {
    destruct (Z.odd (n mod 10)) eqn:Hzodd; [|reflexivity].
    rewrite Zmod_odd in Heven.
    rewrite Hzodd in Heven.
    lia.
  }
  all: rewrite Hodd.
  all: apply tail_odd_prod_fuel_ge_digits_state.
  all: [apply Z.div_pos; lia|].
  all: apply Nat.le_refl.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  entailer!.
  - rewrite <- H5.
    rewrite H3 in H4.
    rewrite <- H4.
    apply digits_state_step_odd; lia.
  - rewrite H3 in H4.
    rewrite <- H4.
    apply digits_state_step_odd; lia.
  - assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    lia.
  - apply Z.div_pos; lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  entailer!.
  - rewrite <- H5.
    rewrite H4.
    apply digits_state_step_odd; lia.
  - rewrite <- H4.
    apply digits_state_step_odd; lia.
  - assert (0 <= n mod 10 < 10) by (apply Z.mod_pos_bound; lia).
    lia.
  - apply Z.div_pos; lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_3 : p131_digits_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  entailer!.
  - rewrite <- H5.
    rewrite H3 in H4.
    rewrite <- H4.
    apply digits_state_step_even; lia.
  - rewrite H3 in H4.
    rewrite <- H4.
    apply digits_state_step_even; lia.
  - exact H2.
  - apply Z.div_pos; lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_4 : p131_digits_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  entailer!.
  - rewrite <- H5.
    rewrite H4.
    apply digits_state_step_even; lia.
  - rewrite <- H4.
    apply digits_state_step_even; lia.
  - exact H2.
  - apply Z.div_pos; lia.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  unfold problem_131_spec.
  entailer!.
  assert (n = 0) by lia.
  subst n.
  rewrite H4.
  unfold digits_state.
  simpl.
  rewrite Z.eqb_neq by lia.
  reflexivity.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  unfold problem_131_spec.
  entailer!.
  assert (n = 0) by lia.
  subst n.
  rewrite H4.
  unfold digits_state.
  simpl.
  rewrite Z.eqb_refl.
  reflexivity.
Qed.
