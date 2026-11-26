Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260617_1205269927_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

Lemma p131_odd_rem_true : forall d,
  0 <= d -> d < 10 -> Z.rem d 2 = 1 -> Z.odd d = true.
Proof.
  intros d Hd0 Hd10 Hrem.
  rewrite Zodd_rem.
  destruct (Z.eqb (Z.rem d 2) 0) eqn:E.
  - apply Z.eqb_eq in E. lia.
  - reflexivity.
Qed.

Lemma p131_odd_rem_false : forall d,
  0 <= d -> d < 10 -> Z.rem d 2 <> 1 -> Z.odd d = false.
Proof.
  intros d Hd0 Hd10 Hrem.
  rewrite Zodd_rem.
  destruct (Z.eqb (Z.rem d 2) 0) eqn:E; auto.
  apply Z.eqb_neq in E.
  pose proof (Z.rem_bound_pos d 2 Hd0 ltac:(lia)) as Hb.
  lia.
Qed.

Lemma p131_tail_has1_ge_prod : forall fuel n prod,
  0 <= n -> 1 <= prod -> prod <= tail_odd_prod_fuel fuel n prod 1.
Proof.
  induction fuel as [|fuel IH]; intros n prod Hn Hprod; simpl.
  - lia.
  - destruct (Z.leb_spec n 0).
    + lia.
    + set (d := Z.rem n 10).
      destruct (Z.odd d) eqn:Hodd.
      * assert (0 <= d < 10) as Hd_bounds.
        { subst d. apply Z.rem_bound_pos; lia. }
        assert (d <> 0) as Hd_nonzero.
        { intro C. assert (Z.rem d 2 = 0) as Hz by (rewrite C; reflexivity). rewrite Zodd_rem in Hodd. rewrite Hz in Hodd. discriminate. }
        assert (1 <= d) by lia.
        pose proof (IH (n ÷ 10) (prod * d)) as Hrec.
        assert (0 <= n ÷ 10) by (apply Z.quot_pos; lia).
        specialize (Hrec H1 ltac:(nia)).
        nia.
      * apply IH.
        { apply Z.quot_pos; lia. }
        { exact Hprod. }
Qed.

Lemma p131_tail_fuel_sufficient : forall fuel n prod has,
  (Z.to_nat n <= fuel)%nat -> 0 <= n ->
  tail_odd_prod_fuel fuel n prod has = tail_odd_prod_fuel (Z.to_nat n) n prod has.
Proof.
  induction fuel as [fuel IH] using lt_wf_ind.
  intros n prod has Hfuel Hnnonneg.
  destruct fuel as [|fuel'].
  - assert (Z.to_nat n = O) by lia.
    assert (n = 0) by (pose proof (Z2Nat.id n Hnnonneg); lia).
    subst n. simpl. reflexivity.
  - destruct (Z.leb_spec n 0) as [Hnle|Hngt].
    + assert (n = 0) by lia. subst n. simpl. reflexivity.
    + assert (Htn: exists nf, Z.to_nat n = S nf).
      { destruct (Z.to_nat n) eqn:E.
        - pose proof (Z2Nat.id n (ltac:(lia))). lia.
        - eauto. }
      destruct Htn as [nf Hnf].
      rewrite Hnf. simpl.
      destruct (Z.leb_spec n 0); try lia.
      set (q := n ÷ 10).
      assert (Hqnonneg: 0 <= q) by (subst q; apply Z.quot_pos; lia).
      assert (Hqlt: q < n) by (subst q; apply Z.quot_lt; lia).
      assert (Hqnatlt: (Z.to_nat q < Z.to_nat n)%nat).
      { apply Z2Nat.inj_lt; lia. }
      assert (Hq_le_fuel': (Z.to_nat q <= fuel')%nat) by lia.
      assert (Hq_le_nf: (Z.to_nat q <= nf)%nat) by lia.
      destruct (Z.odd (Z.rem n 10)).
      * transitivity (tail_odd_prod_fuel (Z.to_nat q) q (prod * Z.rem n 10) 1).
        { apply IH; lia. }
        symmetry. apply IH; lia.
      * transitivity (tail_odd_prod_fuel (Z.to_nat q) q prod has).
        { apply IH; lia. }
        symmetry. apply IH; lia.
Qed.

Lemma p131_digits_odd_step : forall n_pre n d prod has,
  problem_131_pre n_pre -> 1 <= n_pre -> 0 < n -> n <= n_pre ->
  0 <= d -> d < 10 -> d = Z.rem n 10 -> Z.rem d 2 = 1 ->
  1 <= prod -> prod <= INT_MAX -> 0 <= has -> has <= 1 ->
  digits_state n prod has = digits_state n_pre 1 0 -> tail_odd_prod n_pre <= INT_MAX ->
  prod * d <= INT_MAX /\ digits_state (n ÷ 10) (prod * d) 1 = digits_state n_pre 1 0.
Proof.
  intros n_pre n d prod has Hpre Hnpre Hn Hnn Hd0 Hd10 Hdeq Hodd Hprod Hprodmax Hhas0 Hhas1 Hstate Htail.
  unfold problem_131_pre in Hpre.
  unfold tail_odd_prod, digits_state in *.
  assert (Htn: Z.to_nat n = S (Z.to_nat (n - 1))).
  { replace n with (Z.succ (n - 1)) at 1 by lia.
    rewrite Z2Nat.inj_succ by lia.
    replace (Z.succ (n - 1) - 1) with (n - 1) by lia.
    reflexivity. }
  rewrite Htn in Hstate. simpl in Hstate.
  destruct (Z.leb_spec n 0); try lia.
  assert (Hoddn: Z.odd (Z.rem n 10) = true).
  { rewrite <- Hdeq. apply p131_odd_rem_true; lia. }
  rewrite Hoddn in Hstate.
  assert (Hqnonneg: 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
  assert (Hq_lt: n ÷ 10 < n) by (apply Z.quot_lt; lia).
  assert (Hq_fuel: (Z.to_nat (n ÷ 10) <= Z.to_nat (n - 1))%nat).
  { apply Z2Nat.inj_le; lia. }
  rewrite <- Hdeq in Hstate.
  assert (Hstable: tail_odd_prod_fuel (Z.to_nat (n - 1)) (n ÷ 10) (prod * d) 1 =
                   tail_odd_prod_fuel (Z.to_nat (n ÷ 10)) (n ÷ 10) (prod * d) 1).
  { apply p131_tail_fuel_sufficient; lia. }
  split.
  - pose proof (p131_tail_has1_ge_prod (Z.to_nat (n - 1)) (n ÷ 10) (prod * d) Hqnonneg) as Hge.
    assert (1 <= d) as Hdpos.
    { assert (d <> 0) as Hdneq.
      { intro C. assert (Z.rem d 2 = 0) as Hz by (rewrite C; reflexivity). lia. }
      lia. }
    assert (1 <= prod * d) as Hpdpos.
    { nia. }
    specialize (Hge Hpdpos).
    rewrite Hstate in Hge.
    lia.
  - rewrite <- Hstable. exact Hstate.
Qed.

Lemma p131_digits_even_step : forall n_pre n d prod has,
  Z.rem d 2 <> 1 -> problem_131_pre n_pre -> 1 <= n_pre -> 0 < n -> n <= n_pre ->
  0 <= d -> d < 10 -> d = Z.rem n 10 ->
  1 <= prod -> prod <= INT_MAX -> 0 <= has -> has <= 1 ->
  digits_state n prod has = digits_state n_pre 1 0 -> tail_odd_prod n_pre <= INT_MAX ->
  digits_state (n ÷ 10) prod has = digits_state n_pre 1 0.
Proof.
  intros n_pre n d prod has Hnot Hpre Hnpre Hn Hnn Hd0 Hd10 Hdeq Hprod Hprodmax Hhas0 Hhas1 Hstate Htail.
  unfold problem_131_pre in Hpre.
  unfold tail_odd_prod, digits_state in *.
  assert (Htn: Z.to_nat n = S (Z.to_nat (n - 1))).
  { replace n with (Z.succ (n - 1)) at 1 by lia.
    rewrite Z2Nat.inj_succ by lia.
    replace (Z.succ (n - 1) - 1) with (n - 1) by lia.
    reflexivity. }
  rewrite Htn in Hstate. simpl in Hstate.
  destruct (Z.leb_spec n 0); try lia.
  assert (Hevenn: Z.odd (Z.rem n 10) = false).
  { rewrite <- Hdeq. apply p131_odd_rem_false; lia. }
  rewrite Hevenn in Hstate.
  assert (Hqnonneg: 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
  assert (Hq_lt: n ÷ 10 < n) by (apply Z.quot_lt; lia).
  assert (Hq_fuel: (Z.to_nat (n ÷ 10) <= Z.to_nat (n - 1))%nat).
  { apply Z2Nat.inj_le; lia. }
  assert (Hstable: tail_odd_prod_fuel (Z.to_nat (n - 1)) (n ÷ 10) prod has =
                   tail_odd_prod_fuel (Z.to_nat (n ÷ 10)) (n ÷ 10) prod has).
  { apply p131_tail_fuel_sufficient; lia. }
  rewrite <- Hstable. exact Hstate.
Qed.

Lemma p131_digits_done_nonzero : forall n_pre prod,
  problem_131_pre n_pre -> digits_state 0 prod 1 = digits_state n_pre 1 0 ->
  problem_131_spec n_pre prod.
Proof.
  intros n_pre prod Hpre Hstate.
  unfold problem_131_spec, problem_131_pre in *.
  split; [lia|].
  unfold digits_state in Hstate. simpl in Hstate.
  exact Hstate.
Qed.

Lemma p131_digits_done_zero : forall n_pre prod,
  problem_131_pre n_pre -> digits_state 0 prod 0 = digits_state n_pre 1 0 ->
  problem_131_spec n_pre 0.
Proof.
  intros n_pre prod Hpre Hstate.
  unfold problem_131_spec, problem_131_pre in *.
  split; [lia|].
  unfold digits_state in Hstate. simpl in Hstate.
  exact Hstate.
Qed.

Lemma proof_of_p131_digits_entail_wit_2 : p131_digits_entail_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures); try solve [dump_pre_spatial; unfold problem_131_pre in *; try apply Z.rem_nonneg; try apply Z.rem_bound_pos; lia | cancel].
Qed.

Lemma proof_of_p131_digits_entail_wit_3 : p131_digits_entail_wit_3.
Proof.
  pre_process.
  pose proof (p131_digits_odd_step n_pre n d prod has H0 H1 H2 H3 H4 H5 H6 H H7 H8 H9 H10 H11 H12) as [? ?].
  assert (1 <= d) as Hdpos.
  { assert (d <> 0) as Hdneq.
    { intro C. assert (Z.rem d 2 = 0) by (rewrite C; reflexivity). lia. }
    lia. }
  assert (0 < prod * d) by nia.
  assert (1 <= prod * d) by nia.
  repeat (split_pure_spatial || split_pures); try solve [dump_pre_spatial; unfold problem_131_pre in *; nia | cancel].
Qed.

Lemma proof_of_p131_digits_entail_wit_4_1 : p131_digits_entail_wit_4_1.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures); try solve [dump_pre_spatial; unfold problem_131_pre in *; try apply Z.quot_pos; try (apply Z.quot_le_upper_bound; lia); nia | cancel].
Qed.

Lemma proof_of_p131_digits_entail_wit_4_2 : p131_digits_entail_wit_4_2.
Proof.
  pre_process.
  pose proof (p131_digits_even_step n_pre n d prod has H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12) as Hstep.
  repeat (split_pure_spatial || split_pures); try solve [dump_pre_spatial; unfold problem_131_pre in *; try apply Z.quot_pos; try (apply Z.quot_le_upper_bound; lia); lia | cancel].
Qed.

Lemma proof_of_p131_digits_return_wit_1 : p131_digits_return_wit_1.
Proof.
  pre_process.
  assert (has = 1) by lia. subst has.
  assert (n = 0) by lia. subst n.
  pose proof (p131_digits_done_nonzero n_pre prod H0 H8) as Hspec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. exact Hspec.
Qed.

Lemma proof_of_p131_digits_return_wit_2 : p131_digits_return_wit_2.
Proof.
  pre_process.
  subst has.
  assert (n = 0) by lia. subst n.
  pose proof (p131_digits_done_zero n_pre prod H0 H8) as Hspec.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. exact Hspec.
Qed.
