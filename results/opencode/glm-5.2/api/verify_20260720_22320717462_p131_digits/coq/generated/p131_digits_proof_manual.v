Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260720_22320717462_p131_digits Require Import p131_digits_goal.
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
  split_pures.
    + dump_pre_spatial.
      assert (Hquot_nn : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      assert (Hrem_nn : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
      assert (Hrem_lt : Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Hodd : Z.odd (Z.rem n 10) = true).
      { rewrite Zodd_rem. destruct (Z.eqb (Z.rem (Z.rem n 10) 2) 0) eqn:E.
        - apply Z.eqb_eq in E. lia.
        - reflexivity. }
      assert (Hqr : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem; lia).
      assert (Hquot_lt : Z.quot n 10 < n) by lia.
      assert (Hfuel_suff : forall (n0 : Z) (fuel : nat) (p h : Z),
        0 <= n0 -> (Z.to_nat n0 <= fuel)%nat ->
        tail_odd_prod_fuel fuel n0 p h = tail_odd_prod_fuel (Z.to_nat n0) n0 p h).
      { apply (well_founded_induction (well_founded_ltof Z (fun x => Z.to_nat x))
        (fun x => forall (fuel : nat) (p h : Z), 0 <= x -> (Z.to_nat x <= fuel)%nat ->
          tail_odd_prod_fuel fuel x p h = tail_odd_prod_fuel (Z.to_nat x) x p h)).
        intros x IHx fuel p h Hx Hfuelx.
        destruct fuel as [|fuel'].
        - destruct (Z.to_nat x) eqn:Ex; [reflexivity | lia].
        - destruct (Z_le_dec x 0) as [Hlex | Hgtx].
          + assert (x = 0) by lia. subst. simpl. reflexivity.
          + assert (Hxpos : 0 < x) by lia.
            assert (Hqx_nn : 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
            assert (Hqrx : x = 10 * Z.quot x 10 + Z.rem x 10) by (apply Z.quot_rem; lia).
            assert (Hremx_nn : 0 <= Z.rem x 10) by (apply Z.rem_bound_pos; lia).
            assert (Hqx_lt : Z.quot x 10 < x) by lia.
            assert (Hqx_nat_lt : (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat)
              by (apply Z2Nat.inj_lt; [lia | lia | lia]).
            assert (Hqx_le_fuel' : (Z.to_nat (Z.quot x 10) <= fuel')%nat) by lia.
            assert (Hqx_le_pred : (Z.to_nat (Z.quot x 10) <= Nat.pred (Z.to_nat x))%nat) by lia.
            replace (Z.to_nat x) with (S (Nat.pred (Z.to_nat x))).
            2: { destruct (Z.to_nat x); [lia | reflexivity]. }
            simpl. assert (Hlexb : Z.leb x 0 = false) by lia. rewrite Hlexb. simpl.
            destruct (Z.odd (Z.rem x 10)).
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' (p * Z.rem x 10) 1 Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) (p * Z.rem x 10) 1 Hqx_nn Hqx_le_pred).
               reflexivity.
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' p h Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) p h Hqx_nn Hqx_le_pred).
               reflexivity. }
      assert (Hmono : forall (x : Z), 0 <= x -> forall (p : Z), p >= 0 -> p <= digits_state x p 1).
      { assert (Hwf : forall (x : Z), 0 <= x -> forall (p : Z), p >= 0 -> p <= digits_state x p 1).
        { apply (well_founded_induction (well_founded_ltof Z (fun x => Z.to_nat x))
          (fun x => 0 <= x -> forall (p : Z), p >= 0 -> p <= digits_state x p 1)).
          intros x IHx Hx p Hp.
          destruct (Z_le_dec x 0) as [Hlex | Hgtx].
          - assert (x = 0) by lia. subst. unfold digits_state. simpl. lia.
          - assert (Hxpos : 0 < x) by lia.
            assert (Hqx_nn : 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
            assert (Hqrx : x = 10 * Z.quot x 10 + Z.rem x 10) by (apply Z.quot_rem; lia).
            assert (Hremx_nn : 0 <= Z.rem x 10) by (apply Z.rem_bound_pos; lia).
            assert (Hqx_lt : Z.quot x 10 < x) by lia.
            assert (Hqx_nat_lt : (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat)
              by (apply Z2Nat.inj_lt; [lia | lia | lia]).
            assert (Hqx_le_pred : (Z.to_nat (Z.quot x 10) <= Nat.pred (Z.to_nat x))%nat) by lia.
            unfold digits_state.
            replace (Z.to_nat x) with (S (Nat.pred (Z.to_nat x))).
            2: { destruct (Z.to_nat x); [lia | reflexivity]. }
            simpl. assert (Hlexb : Z.leb x 0 = false) by lia. rewrite Hlexb. simpl.
            destruct (Z.odd (Z.rem x 10)) eqn:Hxodd.
            + rewrite (Hfuel_suff (Z.quot x 10) (Nat.pred (Z.to_nat x)) (p * Z.rem x 10) 1 Hqx_nn Hqx_le_pred).
              assert (Hrem_ne0 : Z.rem x 10 <> 0) by (intro Habs; rewrite Habs in Hxodd; simpl in Hxodd; discriminate).
              assert (Hge : p * Z.rem x 10 <= digits_state (Z.quot x 10) (p * Z.rem x 10) 1).
              { apply (IHx (Z.quot x 10) Hqx_nat_lt Hqx_nn). nia. }
              transitivity (p * Z.rem x 10); [nia | exact Hge].
            + rewrite (Hfuel_suff (Z.quot x 10) (Nat.pred (Z.to_nat x)) p 1 Hqx_nn Hqx_le_pred).
              apply (IHx (Z.quot x 10) Hqx_nat_lt Hqx_nn). exact Hp. }
        exact Hwf. }
      assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1).
      { unfold digits_state.
        assert (Hrem_fuel : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
        assert (Hqr_fuel : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem; lia).
        assert (Hfuel_ok : (Z.to_nat (Z.quot n 10) <= Nat.pred (Z.to_nat n))%nat).
        { assert (Hqn : (Z.to_nat (Z.quot n 10) < Z.to_nat n)%nat)
            by (apply Z2Nat.inj_lt; [lia | lia | lia]).
          assert (Hpred_eq : Nat.pred (Z.to_nat n) = (Z.to_nat n - 1)%nat) by (destruct (Z.to_nat n); simpl; lia).
          rewrite Hpred_eq. lia. }
        assert (Hpos_nat : (Z.to_nat 0 < Z.to_nat n)%nat) by (apply Z2Nat.inj_lt; lia).
        replace (Z.to_nat n) with (S (Nat.pred (Z.to_nat n))).
        2: { destruct (Z.to_nat n); [lia | reflexivity]. }
        simpl. assert (Hleb : Z.leb n 0 = false) by lia. rewrite Hleb. simpl. rewrite Hodd.
        apply (Hfuel_suff (Z.quot n 10) (Nat.pred (Z.to_nat n)) (prod * Z.rem n 10) 1 Hquot_nn Hfuel_ok). }
      assert (Hds_eq : digits_state (Z.quot n 10) (prod * Z.rem n 10) 1 = digits_state n_pre 1 0).
      { rewrite <- Hstep. assumption. }
      assert (Hmono_val : prod * Z.rem n 10 <= digits_state (Z.quot n 10) (prod * Z.rem n 10) 1).
      { apply Hmono; nia. }
      assert (Htop : digits_state n_pre 1 0 <= INT_MAX).
      { unfold tail_odd_prod in *. assumption. }
      rewrite Hds_eq in Hmono_val.
      nia.
    + dump_pre_spatial.
      assert (Hrem_nn : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
      assert (Hnonneg : 0 <= prod * Z.rem n 10) by nia.
      lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assert (Hn : 0 <= n) by assumption.
      pose proof (Z.quot_pos n 10 Hn ltac:(lia)). assumption.
    + dump_pre_spatial.
      assert (Hrem_nn : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
      assert (Hrem_lt : Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Hodd : Z.odd (Z.rem n 10) = true).
      { rewrite Zodd_rem. destruct (Z.eqb (Z.rem (Z.rem n 10) 2) 0) eqn:E.
        - apply Z.eqb_eq in E. lia.
        - reflexivity. }
      assert (Hrem_ne0 : Z.rem n 10 <> 0) by (intro Habs; rewrite Habs in Hodd; simpl in Hodd; discriminate).
      assert (Hrem_ge1 : 1 <= Z.rem n 10) by lia.
      nia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hquot_nn : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      assert (Hodd : Z.odd (Z.rem n 10) = true).
      { rewrite Zodd_rem. destruct (Z.eqb (Z.rem (Z.rem n 10) 2) 0) eqn:E.
        - apply Z.eqb_eq in E. lia.
        - reflexivity. }
      assert (Hfuel_suff : forall (n0 : Z) (fuel : nat) (p h : Z),
        0 <= n0 -> (Z.to_nat n0 <= fuel)%nat ->
        tail_odd_prod_fuel fuel n0 p h = tail_odd_prod_fuel (Z.to_nat n0) n0 p h).
      { apply (well_founded_induction (well_founded_ltof Z (fun x => Z.to_nat x))
        (fun x => forall (fuel : nat) (p h : Z), 0 <= x -> (Z.to_nat x <= fuel)%nat ->
          tail_odd_prod_fuel fuel x p h = tail_odd_prod_fuel (Z.to_nat x) x p h)).
        intros x IHx fuel p h Hx Hfuelx.
        destruct fuel as [|fuel'].
        - destruct (Z.to_nat x) eqn:Ex; [reflexivity | lia].
        - destruct (Z_le_dec x 0) as [Hlex | Hgtx].
          + assert (x = 0) by lia. subst. simpl. reflexivity.
          + assert (Hxpos : 0 < x) by lia.
            assert (Hqx_nn : 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
            assert (Hqrx : x = 10 * Z.quot x 10 + Z.rem x 10) by (apply Z.quot_rem; lia).
            assert (Hremx_nn : 0 <= Z.rem x 10) by (apply Z.rem_bound_pos; lia).
            assert (Hqx_lt : Z.quot x 10 < x) by lia.
            assert (Hqx_nat_lt : (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat)
              by (apply Z2Nat.inj_lt; [lia | lia | lia]).
            assert (Hqx_le_fuel' : (Z.to_nat (Z.quot x 10) <= fuel')%nat) by lia.
            assert (Hqx_le_pred : (Z.to_nat (Z.quot x 10) <= Nat.pred (Z.to_nat x))%nat) by lia.
            replace (Z.to_nat x) with (S (Nat.pred (Z.to_nat x))).
            2: { destruct (Z.to_nat x); [lia | reflexivity]. }
            simpl. assert (Hlexb : Z.leb x 0 = false) by lia. rewrite Hlexb. simpl.
            destruct (Z.odd (Z.rem x 10)).
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' (p * Z.rem x 10) 1 Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) (p * Z.rem x 10) 1 Hqx_nn Hqx_le_pred).
               reflexivity.
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' p h Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) p h Hqx_nn Hqx_le_pred).
               reflexivity. }
      assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) (prod * Z.rem n 10) 1).
      { unfold digits_state.
        assert (Hrem_fuel : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
        assert (Hqr_fuel : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem; lia).
        assert (Hfuel_ok : (Z.to_nat (Z.quot n 10) <= Nat.pred (Z.to_nat n))%nat).
        { assert (Hqn : (Z.to_nat (Z.quot n 10) < Z.to_nat n)%nat)
            by (apply Z2Nat.inj_lt; [lia | lia | lia]).
          assert (Hpred_eq : Nat.pred (Z.to_nat n) = (Z.to_nat n - 1)%nat) by (destruct (Z.to_nat n); simpl; lia).
          rewrite Hpred_eq. lia. }
        assert (Hpos_nat : (Z.to_nat 0 < Z.to_nat n)%nat) by (apply Z2Nat.inj_lt; lia).
        replace (Z.to_nat n) with (S (Nat.pred (Z.to_nat n))).
        2: { destruct (Z.to_nat n); [lia | reflexivity]. }
        simpl. assert (Hleb : Z.leb n 0 = false) by lia. rewrite Hleb. simpl. rewrite Hodd.
        apply (Hfuel_suff (Z.quot n 10) (Nat.pred (Z.to_nat n)) (prod * Z.rem n 10) 1 Hquot_nn Hfuel_ok). }
      rewrite <- Hstep. assumption.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assert (Hn : 0 <= n) by assumption.
      pose proof (Z.quot_pos n 10 Hn ltac:(lia)). assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hquot_nn : 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      assert (Hrem_nn : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
      assert (Hrem_lt : Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Heven : Z.odd (Z.rem n 10) = false).
      { rewrite Zodd_rem. destruct (Z.eqb (Z.rem (Z.rem n 10) 2) 0) eqn:E.
        - reflexivity.
        - apply Z.eqb_neq in E.
          assert (Hmod_nn : 0 <= Z.rem (Z.rem n 10) 2) by (apply Z.rem_bound_pos; lia).
          assert (Hmod_lt : Z.rem (Z.rem n 10) 2 < 2) by (apply Z.rem_bound_pos; lia).
          lia. }
      assert (Hfuel_suff : forall (n0 : Z) (fuel : nat) (p h : Z),
        0 <= n0 -> (Z.to_nat n0 <= fuel)%nat ->
        tail_odd_prod_fuel fuel n0 p h = tail_odd_prod_fuel (Z.to_nat n0) n0 p h).
      { apply (well_founded_induction (well_founded_ltof Z (fun x => Z.to_nat x))
        (fun x => forall (fuel : nat) (p h : Z), 0 <= x -> (Z.to_nat x <= fuel)%nat ->
          tail_odd_prod_fuel fuel x p h = tail_odd_prod_fuel (Z.to_nat x) x p h)).
        intros x IHx fuel p h Hx Hfuelx.
        destruct fuel as [|fuel'].
        - destruct (Z.to_nat x) eqn:Ex; [reflexivity | lia].
        - destruct (Z_le_dec x 0) as [Hlex | Hgtx].
          + assert (x = 0) by lia. subst. simpl. reflexivity.
          + assert (Hxpos : 0 < x) by lia.
            assert (Hqx_nn : 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
            assert (Hqrx : x = 10 * Z.quot x 10 + Z.rem x 10) by (apply Z.quot_rem; lia).
            assert (Hremx_nn : 0 <= Z.rem x 10) by (apply Z.rem_bound_pos; lia).
            assert (Hqx_lt : Z.quot x 10 < x) by lia.
            assert (Hqx_nat_lt : (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat)
              by (apply Z2Nat.inj_lt; [lia | lia | lia]).
            assert (Hqx_le_fuel' : (Z.to_nat (Z.quot x 10) <= fuel')%nat) by lia.
            assert (Hqx_le_pred : (Z.to_nat (Z.quot x 10) <= Nat.pred (Z.to_nat x))%nat) by lia.
            replace (Z.to_nat x) with (S (Nat.pred (Z.to_nat x))).
            2: { destruct (Z.to_nat x); [lia | reflexivity]. }
            simpl. assert (Hlexb : Z.leb x 0 = false) by lia. rewrite Hlexb. simpl.
            destruct (Z.odd (Z.rem x 10)).
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' (p * Z.rem x 10) 1 Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) (p * Z.rem x 10) 1 Hqx_nn Hqx_le_pred).
               reflexivity.
            -- rewrite (IHx (Z.quot x 10) Hqx_nat_lt fuel' p h Hqx_nn Hqx_le_fuel').
               rewrite (IHx (Z.quot x 10) Hqx_nat_lt (Nat.pred (Z.to_nat x)) p h Hqx_nn Hqx_le_pred).
               reflexivity. }
      assert (Hstep : digits_state n prod has = digits_state (Z.quot n 10) prod has).
      { unfold digits_state.
        assert (Hrem_fuel : 0 <= Z.rem n 10) by (apply Z.rem_bound_pos; lia).
        assert (Hqr_fuel : n = 10 * Z.quot n 10 + Z.rem n 10) by (apply Z.quot_rem; lia).
        assert (Hfuel_ok : (Z.to_nat (Z.quot n 10) <= Nat.pred (Z.to_nat n))%nat).
        { assert (Hqn : (Z.to_nat (Z.quot n 10) < Z.to_nat n)%nat)
            by (apply Z2Nat.inj_lt; [lia | lia | lia]).
          assert (Hpred_eq : Nat.pred (Z.to_nat n) = (Z.to_nat n - 1)%nat) by (destruct (Z.to_nat n); simpl; lia).
          rewrite Hpred_eq. lia. }
        assert (Hpos_nat : (Z.to_nat 0 < Z.to_nat n)%nat) by (apply Z2Nat.inj_lt; lia).
        replace (Z.to_nat n) with (S (Nat.pred (Z.to_nat n))).
        2: { destruct (Z.to_nat n); [lia | reflexivity]. }
        simpl. assert (Hleb : Z.leb n 0 = false) by lia. rewrite Hleb. simpl. rewrite Heven.
        apply (Hfuel_suff (Z.quot n 10) (Nat.pred (Z.to_nat n)) prod has Hquot_nn Hfuel_ok). }
      rewrite <- Hstep. assumption.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_131_spec.
      split; [lia | ].
      assert (Hn : n = 0) by lia.
      assert (Hh : has = 1) by lia.
      subst.
      unfold digits_state in *.
      simpl in *.
      assumption.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_131_spec.
      split; [lia | ].
      assert (Hn : n = 0) by lia.
      assert (Hh : has = 0) by lia.
      subst.
      unfold digits_state in *.
      simpl in *.
      assumption.
Qed.
