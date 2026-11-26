Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Arith.Wf_nat.
Require Import p131_digits.

Local Open Scope Z_scope.

Lemma Z_to_nat_nonpos : forall n : Z, n <= 0 -> Z.to_nat n = O.
Proof.
  intros n Hn. destruct n; simpl; [reflexivity | lia | reflexivity].
Qed.

Lemma Z_to_nat_pos_pred : forall n : Z, 0 < n -> Z.to_nat n = S (Nat.pred (Z.to_nat n)).
Proof.
  intros n Hn.
  destruct (Z.to_nat n) eqn:E.
  - exfalso. assert (n <= 0) by (destruct n; simpl in E; try lia; reflexivity || lia). lia.
  - reflexivity.
Qed.

Lemma tail_odd_prod_fuel_sufficient : forall (fuel : nat) (n prod has : Z),
  (Z.to_nat n <= fuel)%nat ->
  tail_odd_prod_fuel fuel n prod has = tail_odd_prod_fuel (Z.to_nat n) n prod has.
Proof.
  intro fuel.
  refine (Wf_nat.lt_wf_rec fuel
    (fun f => forall (n prod has : Z), (Z.to_nat n <= f)%nat ->
              tail_odd_prod_fuel f n prod has = tail_odd_prod_fuel (Z.to_nat n) n prod has) _).
  intros f' IH n prod has Hle.
  destruct f' as [|f''].
  - simpl.
    assert (Hzn : Z.to_nat n = O) by (apply Z_to_nat_nonpos; lia).
    rewrite Hzn. simpl. reflexivity.
  - destruct (Z.leb n 0) eqn:Hleb.
    + assert (Hnle : n <= 0) by (apply Z.leb_le; exact Hleb).
      simpl. rewrite Hleb. simpl.
      assert (Hzn : Z.to_nat n = O) by (apply Z_to_nat_nonpos; exact Hnle).
      rewrite Hzn. simpl. reflexivity.
    + assert (Hnpos : 0 < n).
      { assert (Hnneg : ~ (n <= 0)).
        { intro Hle0. apply Z.leb_le in Hle0. rewrite Hle0 in Hleb. discriminate. }
        lia. }
      assert (Hk : Z.to_nat n = S (Nat.pred (Z.to_nat n))) by (apply Z_to_nat_pos_pred; lia).
      assert (Hrem : 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Hquot : 0 <= Z.quot n 10 < n).
      { assert (Hqr : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem'; lia).
        split; [apply Z.quot_pos; lia | nia]. }
      assert (Hqzn : (Z.to_nat (Z.quot n 10) <= Nat.pred (Z.to_nat n))%nat).
      { apply Nat.lt_le_pred. apply Z2Nat.inj_lt; lia. }
      assert (Hqf : (Z.to_nat (Z.quot n 10) <= f'')%nat) by lia.
      simpl. rewrite Hleb. simpl.
      rewrite Hk. simpl. rewrite Hleb. simpl.
      destruct (Z.odd (Z.rem n 10)) eqn:Heq.
      * transitivity (tail_odd_prod_fuel (Z.to_nat (Z.quot n 10)) (Z.quot n 10) (prod * Z.rem n 10) 1).
        { apply IH; lia. }
        symmetry. apply IH; lia.
      * transitivity (tail_odd_prod_fuel (Z.to_nat (Z.quot n 10)) (Z.quot n 10) prod has).
        { apply IH; lia. }
        symmetry. apply IH; lia.
Qed.

Lemma digits_state_step : forall (n prod has : Z),
  n > 0 ->
  digits_state n prod has =
    (if Z.odd (Z.rem n 10) then
       digits_state (Z.quot n 10) (prod * (Z.rem n 10)) 1
     else
       digits_state (Z.quot n 10) prod has).
Proof.
  intros n prod has Hnpos.
  unfold digits_state.
  assert (Hk : Z.to_nat n = S (Nat.pred (Z.to_nat n))) by (apply Z_to_nat_pos_pred; lia).
  rewrite Hk. simpl. assert (Hnleb : Z.leb n 0 = false) by (apply Z.leb_gt; lia).
  rewrite Hnleb. simpl.
  assert (Hrem : 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
  assert (Hquot : 0 <= Z.quot n 10 < n).
  { assert (Hqr : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem'; lia).
    split; [apply Z.quot_pos; lia | nia]. }
  assert (Hqzn : (Z.to_nat (Z.quot n 10) <= Nat.pred (Z.to_nat n))%nat).
  { apply Nat.lt_le_pred. apply Z2Nat.inj_lt; lia. }
  destruct (Z.odd (Z.rem n 10)) eqn:Heq.
  - apply tail_odd_prod_fuel_sufficient. exact Hqzn.
  - apply tail_odd_prod_fuel_sufficient. exact Hqzn.
Qed.

Lemma tail_odd_prod_fuel_lower : forall (fuel : nat) (n prod : Z),
  0 <= n -> 0 <= prod ->
  prod <= tail_odd_prod_fuel fuel n prod 1.
Proof.
  induction fuel as [|f' IH]; intros n prod Hn Hprod.
  - cbn. lia.
  - destruct (Z.leb n 0) eqn:Hleb.
    + simpl. rewrite Hleb. cbn. lia.
    + assert (Hnpos : 0 < n).
      { assert (Hnneg : ~ (n <= 0)).
        { intro Hle0. apply Z.leb_le in Hle0. rewrite Hle0 in Hleb. discriminate. }
        lia. }
      simpl. rewrite Hleb. simpl.
      assert (Hrem : 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Hquot_nn : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      destruct (Z.odd (Z.rem n 10)) eqn:Heq.
      * assert (Hd_ge_1 : 1 <= Z.rem n 10).
        { apply Z.odd_spec in Heq. destruct Heq as [k Hk].
          assert (Hr2 : 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
          lia. }
        assert (Hprod_d : 0 <= prod * Z.rem n 10) by nia.
        eapply Z.le_trans.
        2: apply IH; assumption.
        nia.
      * apply IH; assumption.
Qed.

Lemma digits_state_lower : forall (n prod : Z),
  0 <= n -> 0 <= prod ->
  prod <= digits_state n prod 1.
Proof.
  intros. unfold digits_state. apply tail_odd_prod_fuel_lower; assumption.
Qed.

Lemma rem_odd_iff : forall (d : Z),
  0 <= d -> (Z.rem d 2 = 1 <-> Z.odd d = true).
Proof.
  intros d Hd. split.
  - intro Hr. apply Z.odd_spec. exists (Z.quot d 2).
    assert (Hqr : d = 2 * Z.quot d 2 + Z.rem d 2) by (apply Z.quot_rem'; lia).
    lia.
  - intro Hodd. apply Z.odd_spec in Hodd. destruct Hodd as [k Hk].
    assert (Hr2 : 0 <= Z.rem d 2 < 2) by (apply Z.rem_bound_pos; lia).
    assert (Hqr : d = 2 * Z.quot d 2 + Z.rem d 2) by (apply Z.quot_rem'; lia).
    lia.
Qed.
