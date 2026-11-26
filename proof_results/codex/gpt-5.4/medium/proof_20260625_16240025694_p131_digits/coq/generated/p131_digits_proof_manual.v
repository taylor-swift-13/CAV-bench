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
From SimpleC.EE.CAV.proof_20260625_16240025694_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

Local Lemma fuel_irrelevant :
  forall fuel n prod has,
    0 <= n ->
    n <= Z.of_nat fuel ->
    tail_odd_prod_fuel fuel n prod has = digits_state n prod has.
Proof.
  apply (well_founded_induction
           lt_wf
           (fun fuel =>
              forall n prod has,
                0 <= n ->
                n <= Z.of_nat fuel ->
                tail_odd_prod_fuel fuel n prod has = digits_state n prod has)).
  intros fuel IH n prod has Hn Hbound.
  destruct fuel as [|fuel'].
  - assert (n = 0) by lia. subst n. reflexivity.
  - unfold digits_state.
    destruct (Z.to_nat n) eqn:Hnat.
    + apply (f_equal Z.of_nat) in Hnat.
      rewrite Z2Nat.id in Hnat by lia.
      assert (n = 0) by lia. subst n. reflexivity.
    + simpl.
      destruct (Z.leb n 0) eqn:Hle.
      * apply Z.leb_le in Hle.
        assert (n = 0) by lia. subst n. reflexivity.
      * assert (Hq0 : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
        assert (Hlt : n ÷ 10 < n).
        { apply Z.quot_lt_upper_bound; lia. }
        assert (Hq_fuel : n ÷ 10 <= Z.of_nat fuel') by lia.
        assert (Hn0_lt : (n0 < S fuel')%nat).
        { apply Nat2Z.inj_lt.
          assert (n = Z.of_nat (S n0)).
          { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
          lia. }
        destruct (Z.odd (Z.rem n 10)) eqn:Hodd.
        -- transitivity (digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
           ++ apply IH; try lia.
           ++ symmetry. apply IH; try lia.
        -- transitivity (digits_state (n ÷ 10) prod has).
           ++ apply IH; try lia.
           ++ symmetry. apply IH; try lia.
Qed.

Local Lemma step_odd :
  forall n prod has,
    0 < n ->
    Z.odd (Z.rem n 10) = true ->
    digits_state n prod has = digits_state (n ÷ 10) (prod * Z.rem n 10) 1.
Proof.
  intros n prod has Hpos Hodd.
  unfold digits_state at 1.
  destruct (Z.to_nat n) eqn:Hnat.
  - apply (f_equal Z.of_nat) in Hnat.
    rewrite Z2Nat.id in Hnat by lia.
    lia.
  - simpl.
    destruct (Z.leb n 0) eqn:Hle.
    { apply Z.leb_le in Hle. lia. }
    rewrite Hodd.
    apply fuel_irrelevant.
    + apply Z.quot_pos; lia.
    + assert (Hlt : n ÷ 10 < n).
      { apply Z.quot_lt_upper_bound; lia. }
      assert (n = Z.of_nat (S n0)).
      { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
      lia.
Qed.

Local Lemma step_even :
  forall n prod has,
    0 < n ->
    Z.odd (Z.rem n 10) = false ->
    digits_state n prod has = digits_state (n ÷ 10) prod has.
Proof.
  intros n prod has Hpos Hodd.
  unfold digits_state at 1.
  destruct (Z.to_nat n) eqn:Hnat.
  - apply (f_equal Z.of_nat) in Hnat.
    rewrite Z2Nat.id in Hnat by lia.
    lia.
  - simpl.
    destruct (Z.leb n 0) eqn:Hle.
    { apply Z.leb_le in Hle. lia. }
    rewrite Hodd.
    apply fuel_irrelevant.
    + apply Z.quot_pos; lia.
    + assert (Hlt : n ÷ 10 < n).
      { apply Z.quot_lt_upper_bound; lia. }
      assert (n = Z.of_nat (S n0)).
      { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
      lia.
Qed.

Lemma proof_of_p131_digits_safety_wit_19 : p131_digits_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - rewrite <- (step_odd n prod has); try lia.
    exact H8.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_pos n 10 H0 ltac:(lia)) as Hrem.
    lia.
Qed.

Lemma proof_of_p131_digits_safety_wit_20 : p131_digits_safety_wit_20.
Proof.
  pre_process.
  split_pures.
  - rewrite <- (step_odd n prod has); try lia.
    exact H8.
  - dump_pre_spatial.
    pose proof (Z.rem_bound_pos n 10 H0 ltac:(lia)) as Hrem.
    lia.
Qed.

Lemma proof_of_p131_digits_entail_wit_1 : p131_digits_entail_wit_1.
Proof.
  pre_process.
  Right.
  Exists n_pre.
  split_pure_spatial.
  - cancel.
  - repeat split; try lia.
    unfold tail_odd_prod, digits_state.
    reflexivity.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_1 : p131_digits_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  Exists n_pre.
  split_pure_spatial.
  - cancel.
  - assert (Hfuel_irrelevant :
        forall fuel n prod has,
          0 <= n ->
          n <= Z.of_nat fuel ->
          tail_odd_prod_fuel fuel n prod has = digits_state n prod has).
    { apply (well_founded_induction
               lt_wf
               (fun fuel =>
                  forall n prod has,
                    0 <= n ->
                    n <= Z.of_nat fuel ->
                    tail_odd_prod_fuel fuel n prod has = digits_state n prod has)).
      intros fuel IH n1 prod1 has1 Hn1 Hbound1.
      destruct fuel as [|fuel'].
      - assert (n1 = 0) by lia. subst n1. reflexivity.
      - unfold digits_state.
        destruct (Z.to_nat n1) eqn:Hnat.
        + apply (f_equal Z.of_nat) in Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          assert (n1 = 0) by lia. subst n1. reflexivity.
        + simpl.
          destruct (n1 <=? 0) eqn:Hle.
          * apply Z.leb_le in Hle.
            assert (n1 = 0) by lia. subst n1. reflexivity.
          * assert (Hpos1 : 0 < n1) by lia.
            assert (Hq0 : 0 <= n1 ÷ 10) by (apply Z.quot_pos; lia).
            assert (Hlt : n1 ÷ 10 < n1).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hn_eq : n1 = Z.of_nat (S n0)).
            { rewrite <- (Z2Nat.id n1) by lia. rewrite Hnat. reflexivity. }
            assert (Hq_fuel : n1 ÷ 10 <= Z.of_nat fuel') by lia.
            assert (Hn0_lt : (n0 < S fuel')%nat).
            { apply Nat2Z.inj_lt. lia. }
            destruct (Z.odd (Z.rem n1 10)) eqn:Hodd1.
            -- transitivity (digits_state (n1 ÷ 10) (prod1 * Z.rem n1 10) 1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia.
            -- transitivity (digits_state (n1 ÷ 10) prod1 has1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia. }
    assert (Hstep :
        digits_state n prod has =
        digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
    { unfold digits_state at 1.
      destruct (Z.to_nat n) eqn:Hnat.
      - apply (f_equal Z.of_nat) in Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        lia.
      - simpl.
        destruct (n <=? 0) eqn:Hle.
        + apply Z.leb_le in Hle. lia.
        + assert (Hodd : Z.odd (Z.rem n 10) = true).
          { apply Zodd_bool_iff.
            exists ((n ÷ 10) mod 2).
            pose proof (Z.quot_rem n 10 ltac:(lia)) as Hqr.
            lia. }
          rewrite Hodd.
          apply Hfuel_irrelevant.
          * apply Z.quot_pos; lia.
          * assert (Hlt : n ÷ 10 < n).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hn_eq : n = Z.of_nat (S n0)).
            { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
            lia. }
    repeat split; try lia.
    + rewrite Hstep. reflexivity.
    + rewrite Hstep. exact H8.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_2 : p131_digits_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  Exists n_pre.
  split_pure_spatial.
  - cancel.
  - assert (Hfuel_irrelevant :
        forall fuel n prod has,
          0 <= n ->
          n <= Z.of_nat fuel ->
          tail_odd_prod_fuel fuel n prod has = digits_state n prod has).
    { apply (well_founded_induction
               lt_wf
               (fun fuel =>
                  forall n prod has,
                    0 <= n ->
                    n <= Z.of_nat fuel ->
                    tail_odd_prod_fuel fuel n prod has = digits_state n prod has)).
      intros fuel IH n1 prod1 has1 Hn1 Hbound1.
      destruct fuel as [|fuel'].
      - assert (n1 = 0) by lia. subst n1. reflexivity.
      - unfold digits_state.
        destruct (Z.to_nat n1) eqn:Hnat.
        + apply (f_equal Z.of_nat) in Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          assert (n1 = 0) by lia. subst n1. reflexivity.
        + simpl.
          destruct (n1 <=? 0) eqn:Hle.
          * apply Z.leb_le in Hle.
            assert (n1 = 0) by lia. subst n1. reflexivity.
          * assert (Hq0 : 0 <= n1 ÷ 10) by (apply Z.quot_pos; lia).
            assert (Hlt : n1 ÷ 10 < n1).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hq_fuel : n1 ÷ 10 <= Z.of_nat fuel') by lia.
            destruct (Z.odd (Z.rem n1 10)) eqn:Hodd1.
            -- transitivity (digits_state (n1 ÷ 10) (prod1 * Z.rem n1 10) 1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia.
            -- transitivity (digits_state (n1 ÷ 10) prod1 has1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia. }
    assert (Hstep :
        digits_state n prod has =
        digits_state (n ÷ 10) (prod * Z.rem n 10) 1).
    { unfold digits_state at 1.
      destruct (Z.to_nat n) eqn:Hnat.
      - apply (f_equal Z.of_nat) in Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        lia.
      - simpl.
        destruct (n <=? 0) eqn:Hle.
        + apply Z.leb_le in Hle. lia.
        + assert (Hodd : Z.odd (Z.rem n 10) = true).
          { apply Zodd_bool_iff.
            exists ((n ÷ 10) mod 2).
            pose proof (Z.quot_rem n 10 ltac:(lia)) as Hqr.
            lia. }
          rewrite Hodd.
          apply Hfuel_irrelevant.
          * apply Z.quot_pos; lia.
          * assert (Hlt : n ÷ 10 < n).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hn_eq : n = Z.of_nat (S n0)).
            { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
            lia. }
    repeat split; try lia.
    + rewrite Hstep. reflexivity.
    + rewrite Hstep. exact H8.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_3 : p131_digits_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  Exists n_pre.
  split_pure_spatial.
  - cancel.
  - assert (Hfuel_irrelevant :
        forall fuel n prod has,
          0 <= n ->
          n <= Z.of_nat fuel ->
          tail_odd_prod_fuel fuel n prod has = digits_state n prod has).
    { apply (well_founded_induction
               lt_wf
               (fun fuel =>
                  forall n prod has,
                    0 <= n ->
                    n <= Z.of_nat fuel ->
                    tail_odd_prod_fuel fuel n prod has = digits_state n prod has)).
      intros fuel IH n1 prod1 has1 Hn1 Hbound1.
      destruct fuel as [|fuel'].
      - assert (n1 = 0) by lia. subst n1. reflexivity.
      - unfold digits_state.
        destruct (Z.to_nat n1) eqn:Hnat.
        + apply (f_equal Z.of_nat) in Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          assert (n1 = 0) by lia. subst n1. reflexivity.
        + simpl.
          destruct (n1 <=? 0) eqn:Hle.
          * apply Z.leb_le in Hle.
            assert (n1 = 0) by lia. subst n1. reflexivity.
          * assert (Hq0 : 0 <= n1 ÷ 10) by (apply Z.quot_pos; lia).
            assert (Hlt : n1 ÷ 10 < n1).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hq_fuel : n1 ÷ 10 <= Z.of_nat fuel') by lia.
            destruct (Z.odd (Z.rem n1 10)) eqn:Hodd1.
            -- transitivity (digits_state (n1 ÷ 10) (prod1 * Z.rem n1 10) 1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia.
            -- transitivity (digits_state (n1 ÷ 10) prod1 has1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia. }
    assert (Hstep :
        digits_state n prod has =
        digits_state (n ÷ 10) prod has).
    { unfold digits_state at 1.
      destruct (Z.to_nat n) eqn:Hnat.
      - apply (f_equal Z.of_nat) in Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        lia.
      - simpl.
        destruct (n <=? 0) eqn:Hle.
        + apply Z.leb_le in Hle. lia.
        + assert (Heven : Z.odd (Z.rem n 10) = false).
          { destruct (Z.odd (Z.rem n 10)) eqn:Hodd; auto.
            exfalso.
            apply H.
            apply Zodd_bool_iff in Hodd.
            destruct Hodd as [k Hk].
            rewrite Hk. lia. }
          rewrite Heven.
          apply Hfuel_irrelevant.
          * apply Z.quot_pos; lia.
          * assert (Hlt : n ÷ 10 < n).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hn_eq : n = Z.of_nat (S n0)).
            { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
            lia. }
    repeat split; try lia.
    + rewrite Hstep. reflexivity.
    + rewrite Hstep. exact H8.
Qed.

Lemma proof_of_p131_digits_entail_wit_2_4 : p131_digits_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  Exists n_pre.
  split_pure_spatial.
  - cancel.
  - assert (Hfuel_irrelevant :
        forall fuel n prod has,
          0 <= n ->
          n <= Z.of_nat fuel ->
          tail_odd_prod_fuel fuel n prod has = digits_state n prod has).
    { apply (well_founded_induction
               lt_wf
               (fun fuel =>
                  forall n prod has,
                    0 <= n ->
                    n <= Z.of_nat fuel ->
                    tail_odd_prod_fuel fuel n prod has = digits_state n prod has)).
      intros fuel IH n1 prod1 has1 Hn1 Hbound1.
      destruct fuel as [|fuel'].
      - assert (n1 = 0) by lia. subst n1. reflexivity.
      - unfold digits_state.
        destruct (Z.to_nat n1) eqn:Hnat.
        + apply (f_equal Z.of_nat) in Hnat.
          rewrite Z2Nat.id in Hnat by lia.
          assert (n1 = 0) by lia. subst n1. reflexivity.
        + simpl.
          destruct (n1 <=? 0) eqn:Hle.
          * apply Z.leb_le in Hle.
            assert (n1 = 0) by lia. subst n1. reflexivity.
          * assert (Hq0 : 0 <= n1 ÷ 10) by (apply Z.quot_pos; lia).
            assert (Hlt : n1 ÷ 10 < n1).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hq_fuel : n1 ÷ 10 <= Z.of_nat fuel') by lia.
            destruct (Z.odd (Z.rem n1 10)) eqn:Hodd1.
            -- transitivity (digits_state (n1 ÷ 10) (prod1 * Z.rem n1 10) 1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia.
            -- transitivity (digits_state (n1 ÷ 10) prod1 has1).
               ++ apply IH; try lia.
               ++ symmetry. apply IH; try lia. }
    assert (Hstep :
        digits_state n prod has =
        digits_state (n ÷ 10) prod has).
    { unfold digits_state at 1.
      destruct (Z.to_nat n) eqn:Hnat.
      - apply (f_equal Z.of_nat) in Hnat.
        rewrite Z2Nat.id in Hnat by lia.
        lia.
      - simpl.
        destruct (n <=? 0) eqn:Hle.
        + apply Z.leb_le in Hle. lia.
        + assert (Heven : Z.odd (Z.rem n 10) = false).
          { destruct (Z.odd (Z.rem n 10)) eqn:Hodd; auto.
            exfalso.
            apply H.
            apply Zodd_bool_iff in Hodd.
            destruct Hodd as [k Hk].
            rewrite Hk. lia. }
          rewrite Heven.
          apply Hfuel_irrelevant.
          * apply Z.quot_pos; lia.
          * assert (Hlt : n ÷ 10 < n).
            { apply Z.quot_lt_upper_bound; lia. }
            assert (Hn_eq : n = Z.of_nat (S n0)).
            { rewrite <- (Z2Nat.id n) by lia. rewrite Hnat. reflexivity. }
            lia. }
    repeat split; try lia.
    + rewrite Hstep. reflexivity.
    + rewrite Hstep. exact H8.
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_131_spec.
    split; [lia|].
    assert (n = 0) by lia.
    subst n.
    rewrite <- H8.
    reflexivity.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_131_spec.
    split; [lia|].
    assert (n = 0) by lia.
    subst n.
    rewrite <- H8.
    reflexivity.
Qed.
