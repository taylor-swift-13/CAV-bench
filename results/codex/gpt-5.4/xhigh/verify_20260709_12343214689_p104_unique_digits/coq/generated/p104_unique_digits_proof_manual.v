Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260709_12343214689_p104_unique_digits Require Import p104_unique_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p104_unique_digits.
Local Open Scope sac.

Lemma proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Proof.
  pre_process.
  left.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; unfold coq_prop; try assumption; try lia.
  - apply odd_scan_init; lia.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_1 : has_only_odd_digits_int_entail_wit_4_1.
Proof.
  pre_process.
  subst u.
  right.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; unfold coq_prop; try assumption; try reflexivity.
  - rewrite zdiv_equiv by lia.
    apply Z.div_pos; lia.
  - rewrite zdiv_equiv by lia.
    apply Z.div_le_upper_bound; lia.
  - rewrite zdiv_equiv by lia.
    assert (0 < num) by lia.
    rewrite (Z.rem_mod_nonneg num 2) in H by lia.
    eapply odd_scan_even.
    + exact H7.
    + exact H8.
    + exact H.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_4_2 : has_only_odd_digits_int_entail_wit_4_2.
Proof.
  pre_process.
  subst u.
  left.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; unfold coq_prop; try assumption; try reflexivity.
  - rewrite zdiv_equiv by lia.
    apply Z.div_pos; lia.
  - rewrite zdiv_equiv by lia.
    apply Z.div_le_upper_bound; lia.
  - rewrite zdiv_equiv by lia.
    assert (0 < num) by lia.
    rewrite (Z.rem_mod_nonneg num 2) in H by lia.
    eapply odd_scan_odd.
    + exact H7.
    + exact H8.
    + exact H.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  assert (Hfuel :
    forall n fuel, (n <= fuel)%nat -> nat_to_digits_fueled n fuel = nat_to_digits n).
  {
    assert (Hstable :
      forall n fuel1 fuel2,
        (n <= fuel1)%nat ->
        (n <= fuel2)%nat ->
        nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2).
    {
      apply (well_founded_induction
               lt_wf
               (fun n =>
                  forall fuel1 fuel2,
                    (n <= fuel1)%nat ->
                    (n <= fuel2)%nat ->
                    nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2)).
      intros n IH fuel1 fuel2 Hle1 Hle2.
      destruct fuel1 as [| fuel1']; destruct fuel2 as [| fuel2'].
      - reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - destruct n as [| n'].
        + simpl. reflexivity.
        + simpl.
          f_equal.
          set (q := (S n' / 10)%nat).
          assert (Hq_lt : (q < S n')%nat).
          {
            subst q.
            apply Nat.div_lt; lia.
          }
          assert (Hq_le_fuel1 : (q <= fuel1')%nat) by lia.
          assert (Hq_le_fuel2 : (q <= fuel2')%nat) by lia.
          apply IH.
          * exact Hq_lt.
          * exact Hq_le_fuel1.
          * exact Hq_le_fuel2.
    }
    intros n fuel Hle.
    unfold nat_to_digits.
    apply Hstable.
    - exact Hle.
    - lia.
  }
  assert (Hdigit_bool : forall d : nat, (d < 10)%nat -> odd_digit_bool_104 d = Nat.odd d).
  {
    intros d Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d]]]]]]]]]]; simpl; try reflexivity; lia.
  }
  assert (Hodd_mod10 : forall n, Nat.odd (n mod 10) = Nat.odd n).
  {
    intros n.
    symmetry.
    rewrite (Nat.div_mod n 10) at 1 by lia.
    rewrite Nat.add_comm.
    apply Nat.odd_add_mul_even.
    exists 5%nat.
    reflexivity.
  }
  assert (Hstep :
    forall n, (0 < n)%nat ->
      has_only_odd_digits_bool n = (Nat.odd n && has_only_odd_digits_bool (n / 10))%bool).
  {
    intros n Hn.
    destruct n as [| n']; [lia |].
    unfold has_only_odd_digits_bool at 1.
    unfold nat_to_digits at 1.
    simpl.
    replace (nat_to_digits_fueled (fst (Nat.divmod n' 9 0 8)) n')
      with (nat_to_digits_fueled ((S n' / 10)%nat) n') by reflexivity.
    rewrite (Hfuel ((S n' / 10)%nat) n').
    2:{
      apply Nat.lt_succ_r.
      apply Nat.div_lt; lia.
    }
    change
      ((odd_digit_bool_104 ((S n' mod 10)%nat) &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool =
       (Nat.odd (S n') &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool).
    rewrite Hdigit_bool by (apply Nat.mod_upper_bound; lia).
    rewrite Hodd_mod10.
    reflexivity.
  }
  assert (Hodd_true_mod1 : forall n, Nat.odd n = true -> (n mod 2 = 1)%nat).
  {
    intros n Hodd.
    apply Nat.eqb_eq.
    rewrite <- Nat.bit0_eqb.
    rewrite Nat.bit0_odd.
    exact Hodd.
  }
  assert (Hodd_false_mod0 : forall n, Nat.odd n = false -> (n mod 2 = 0)%nat).
  {
    intros n Hodd.
    rewrite <- Nat.bit0_odd in Hodd.
    pose proof (proj1 (Nat.testbit_false n 0) Hodd) as Hmod.
    cbn [Nat.pow] in Hmod.
    rewrite Nat.div_1_r in Hmod.
    exact Hmod.
  }
  assert (Heven_false_Z :
    forall z, 0 < z -> z mod 2 = 0 -> has_only_odd_digits_bool (Z.to_nat z) = false).
  {
    intros z Hz Heven.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod : (Z.to_nat z mod 2 = 0)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Heven.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - pose proof (Hodd_true_mod1 _ Hodd). lia.
    - reflexivity.
  }
  assert (Hodd_reduce_Z :
    forall z, 0 < z -> z mod 2 <> 0 ->
      has_only_odd_digits_bool (Z.to_nat z) = has_only_odd_digits_bool (Z.to_nat (z / 10))).
  {
    intros z Hz Hneq.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod1 : z mod 2 = 1) by (pose proof (Z.mod_pos_bound z 2); lia).
    assert (Hmod : (Z.to_nat z mod 2 = 1)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Hmod1.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - simpl. f_equal. symmetry. apply Z2Nat.inj_div; lia.
    - pose proof (Hodd_false_mod0 _ Hodd). lia.
  }
  assert (Hscan_sound :
    forall original num u,
      odd_digit_scan_state original num u ->
      (u = 1 ->
        has_only_odd_digits_bool (Z.to_nat original) =
        has_only_odd_digits_bool (Z.to_nat num)) /\
      (u = 0 -> has_only_odd_digits_bool (Z.to_nat original) = false)).
  {
    intros original0 num0 u0 Hscan.
    induction Hscan.
    - split.
      + intro Hu. subst. reflexivity.
      + intro Hu. discriminate.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. discriminate.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Heven_false_Z; lia.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Hodd_reduce_Z; lia.
      + intro Hu. discriminate.
  }
  pre_process.
  right.
  repeat match goal with
  | H : ?x = ?y |- _ => subst x || subst y
  end.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; try assumption.
  all: try (dump_pre_spatial; lia).
  unfold has_even_digit.
  match goal with
  | Hscan : odd_digit_scan_state ?value ?num 0 |- _ =>
      destruct (Hscan_sound value num 0 Hscan) as [_ Hstate0];
      exact (Hstate0 eq_refl)
  end.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  assert (Hfuel :
    forall n fuel, (n <= fuel)%nat -> nat_to_digits_fueled n fuel = nat_to_digits n).
  {
    assert (Hstable :
      forall n fuel1 fuel2,
        (n <= fuel1)%nat ->
        (n <= fuel2)%nat ->
        nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2).
    {
      apply (well_founded_induction
               lt_wf
               (fun n =>
                  forall fuel1 fuel2,
                    (n <= fuel1)%nat ->
                    (n <= fuel2)%nat ->
                    nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2)).
      intros n IH fuel1 fuel2 Hle1 Hle2.
      destruct fuel1 as [| fuel1']; destruct fuel2 as [| fuel2'].
      - reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - destruct n as [| n'].
        + simpl. reflexivity.
        + simpl.
          f_equal.
          set (q := (S n' / 10)%nat).
          assert (Hq_lt : (q < S n')%nat).
          {
            subst q.
            apply Nat.div_lt; lia.
          }
          assert (Hq_le_fuel1 : (q <= fuel1')%nat) by lia.
          assert (Hq_le_fuel2 : (q <= fuel2')%nat) by lia.
          apply IH.
          * exact Hq_lt.
          * exact Hq_le_fuel1.
          * exact Hq_le_fuel2.
    }
    intros n fuel Hle.
    unfold nat_to_digits.
    apply Hstable.
    - exact Hle.
    - lia.
  }
  assert (Hdigit_bool : forall d : nat, (d < 10)%nat -> odd_digit_bool_104 d = Nat.odd d).
  {
    intros d Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d]]]]]]]]]]; simpl; try reflexivity; lia.
  }
  assert (Hodd_mod10 : forall n, Nat.odd (n mod 10) = Nat.odd n).
  {
    intros n.
    symmetry.
    rewrite (Nat.div_mod n 10) at 1 by lia.
    rewrite Nat.add_comm.
    apply Nat.odd_add_mul_even.
    exists 5%nat.
    reflexivity.
  }
  assert (Hstep :
    forall n, (0 < n)%nat ->
      has_only_odd_digits_bool n = (Nat.odd n && has_only_odd_digits_bool (n / 10))%bool).
  {
    intros n Hn.
    destruct n as [| n']; [lia |].
    unfold has_only_odd_digits_bool at 1.
    unfold nat_to_digits at 1.
    simpl.
    replace (nat_to_digits_fueled (fst (Nat.divmod n' 9 0 8)) n')
      with (nat_to_digits_fueled ((S n' / 10)%nat) n') by reflexivity.
    rewrite (Hfuel ((S n' / 10)%nat) n').
    2:{
      apply Nat.lt_succ_r.
      apply Nat.div_lt; lia.
    }
    change
      ((odd_digit_bool_104 ((S n' mod 10)%nat) &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool =
       (Nat.odd (S n') &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool).
    rewrite Hdigit_bool by (apply Nat.mod_upper_bound; lia).
    rewrite Hodd_mod10.
    reflexivity.
  }
  assert (Hodd_true_mod1 : forall n, Nat.odd n = true -> (n mod 2 = 1)%nat).
  {
    intros n Hodd.
    apply Nat.eqb_eq.
    rewrite <- Nat.bit0_eqb.
    rewrite Nat.bit0_odd.
    exact Hodd.
  }
  assert (Hodd_false_mod0 : forall n, Nat.odd n = false -> (n mod 2 = 0)%nat).
  {
    intros n Hodd.
    rewrite <- Nat.bit0_odd in Hodd.
    pose proof (proj1 (Nat.testbit_false n 0) Hodd) as Hmod.
    cbn [Nat.pow] in Hmod.
    rewrite Nat.div_1_r in Hmod.
    exact Hmod.
  }
  assert (Heven_false_Z :
    forall z, 0 < z -> z mod 2 = 0 -> has_only_odd_digits_bool (Z.to_nat z) = false).
  {
    intros z Hz Heven.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod : (Z.to_nat z mod 2 = 0)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Heven.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - pose proof (Hodd_true_mod1 _ Hodd). lia.
    - reflexivity.
  }
  assert (Hodd_reduce_Z :
    forall z, 0 < z -> z mod 2 <> 0 ->
      has_only_odd_digits_bool (Z.to_nat z) = has_only_odd_digits_bool (Z.to_nat (z / 10))).
  {
    intros z Hz Hneq.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod1 : z mod 2 = 1) by (pose proof (Z.mod_pos_bound z 2); lia).
    assert (Hmod : (Z.to_nat z mod 2 = 1)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Hmod1.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - simpl. f_equal. symmetry. apply Z2Nat.inj_div; lia.
    - pose proof (Hodd_false_mod0 _ Hodd). lia.
  }
  assert (Hscan_sound :
    forall original num u,
      odd_digit_scan_state original num u ->
      (u = 1 ->
        has_only_odd_digits_bool (Z.to_nat original) =
        has_only_odd_digits_bool (Z.to_nat num)) /\
      (u = 0 -> has_only_odd_digits_bool (Z.to_nat original) = false)).
  {
    intros original0 num0 u0 Hscan.
    induction Hscan.
    - split.
      + intro Hu. subst. reflexivity.
      + intro Hu. discriminate.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. discriminate.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Heven_false_Z; lia.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Hodd_reduce_Z; lia.
      + intro Hu. discriminate.
  }
  pre_process.
  left.
  repeat match goal with
  | H : ?x = ?y |- _ => subst x || subst y
  end.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; try assumption.
  all: try (dump_pre_spatial; lia).
  - unfold coq_prop; simpl; lia.
  - unfold coq_prop, only_odd_digits.
    assert (num = 0) by lia.
    subst num.
    destruct (Hscan_sound value_pre 0 1 H5) as [Hstate1 _];
    specialize (Hstate1 eq_refl);
    simpl in Hstate1;
    exact Hstate1.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_3 : has_only_odd_digits_int_return_wit_3.
Proof.
  pre_process.
  assert (Hfuel :
    forall n fuel, (n <= fuel)%nat -> nat_to_digits_fueled n fuel = nat_to_digits n).
  {
    assert (Hstable :
      forall n fuel1 fuel2,
        (n <= fuel1)%nat ->
        (n <= fuel2)%nat ->
        nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2).
    {
      apply (well_founded_induction
               lt_wf
               (fun n =>
                  forall fuel1 fuel2,
                    (n <= fuel1)%nat ->
                    (n <= fuel2)%nat ->
                    nat_to_digits_fueled n fuel1 = nat_to_digits_fueled n fuel2)).
      intros n IH fuel1 fuel2 Hle1 Hle2.
      destruct fuel1 as [| fuel1']; destruct fuel2 as [| fuel2'].
      - reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - assert (n = 0)%nat by lia. subst n. simpl. reflexivity.
      - destruct n as [| n'].
        + simpl. reflexivity.
        + simpl.
          f_equal.
          set (q := (S n' / 10)%nat).
          assert (Hq_lt : (q < S n')%nat).
          {
            subst q.
            apply Nat.div_lt; lia.
          }
          assert (Hq_le_fuel1 : (q <= fuel1')%nat) by lia.
          assert (Hq_le_fuel2 : (q <= fuel2')%nat) by lia.
          apply IH.
          * exact Hq_lt.
          * exact Hq_le_fuel1.
          * exact Hq_le_fuel2.
    }
    intros n fuel Hle.
    unfold nat_to_digits.
    apply Hstable.
    - exact Hle.
    - lia.
  }
  assert (Hdigit_bool : forall d : nat, (d < 10)%nat -> odd_digit_bool_104 d = Nat.odd d).
  {
    intros d Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d]]]]]]]]]]; simpl; try reflexivity; lia.
  }
  assert (Hodd_mod10 : forall n, Nat.odd (n mod 10) = Nat.odd n).
  {
    intros n.
    symmetry.
    rewrite (Nat.div_mod n 10) at 1 by lia.
    rewrite Nat.add_comm.
    apply Nat.odd_add_mul_even.
    exists 5%nat.
    reflexivity.
  }
  assert (Hstep :
    forall n, (0 < n)%nat ->
      has_only_odd_digits_bool n = (Nat.odd n && has_only_odd_digits_bool (n / 10))%bool).
  {
    intros n Hn.
    destruct n as [| n']; [lia |].
    unfold has_only_odd_digits_bool at 1.
    unfold nat_to_digits at 1.
    simpl.
    replace (nat_to_digits_fueled (fst (Nat.divmod n' 9 0 8)) n')
      with (nat_to_digits_fueled ((S n' / 10)%nat) n') by reflexivity.
    rewrite (Hfuel ((S n' / 10)%nat) n').
    2:{
      apply Nat.lt_succ_r.
      apply Nat.div_lt; lia.
    }
    change
      ((odd_digit_bool_104 ((S n' mod 10)%nat) &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool =
       (Nat.odd (S n') &&
        has_only_odd_digits_bool ((S n' / 10)%nat))%bool).
    rewrite Hdigit_bool by (apply Nat.mod_upper_bound; lia).
    rewrite Hodd_mod10.
    reflexivity.
  }
  assert (Hodd_true_mod1 : forall n, Nat.odd n = true -> (n mod 2 = 1)%nat).
  {
    intros n Hodd.
    apply Nat.eqb_eq.
    rewrite <- Nat.bit0_eqb.
    rewrite Nat.bit0_odd.
    exact Hodd.
  }
  assert (Hodd_false_mod0 : forall n, Nat.odd n = false -> (n mod 2 = 0)%nat).
  {
    intros n Hodd.
    rewrite <- Nat.bit0_odd in Hodd.
    pose proof (proj1 (Nat.testbit_false n 0) Hodd) as Hmod.
    cbn [Nat.pow] in Hmod.
    rewrite Nat.div_1_r in Hmod.
    exact Hmod.
  }
  assert (Heven_false_Z :
    forall z, 0 < z -> z mod 2 = 0 -> has_only_odd_digits_bool (Z.to_nat z) = false).
  {
    intros z Hz Heven.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod : (Z.to_nat z mod 2 = 0)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Heven.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - pose proof (Hodd_true_mod1 _ Hodd). lia.
    - reflexivity.
  }
  assert (Hodd_reduce_Z :
    forall z, 0 < z -> z mod 2 <> 0 ->
      has_only_odd_digits_bool (Z.to_nat z) = has_only_odd_digits_bool (Z.to_nat (z / 10))).
  {
    intros z Hz Hneq.
    assert (Hznat : (0 < Z.to_nat z)%nat).
    {
      destruct z; simpl in Hz |- *; lia.
    }
    assert (Hmod1 : z mod 2 = 1) by (pose proof (Z.mod_pos_bound z 2); lia).
    assert (Hmod : (Z.to_nat z mod 2 = 1)%nat).
    {
      assert (Hzmod : Z.to_nat (z mod 2) = (Z.to_nat z mod 2)%nat).
      {
        apply Z2Nat.inj_mod; lia.
      }
      rewrite <- Hzmod.
      rewrite Hmod1.
      reflexivity.
    }
    rewrite (Hstep (Z.to_nat z) Hznat).
    destruct (Nat.odd (Z.to_nat z)) eqn:Hodd.
    - simpl. f_equal. symmetry. apply Z2Nat.inj_div; lia.
    - pose proof (Hodd_false_mod0 _ Hodd). lia.
  }
  assert (Hscan_sound :
    forall original num u,
      odd_digit_scan_state original num u ->
      (u = 1 ->
        has_only_odd_digits_bool (Z.to_nat original) =
        has_only_odd_digits_bool (Z.to_nat num)) /\
      (u = 0 -> has_only_odd_digits_bool (Z.to_nat original) = false)).
  {
    intros original0 num0 u0 Hscan.
    induction Hscan.
    - split.
      + intro Hu. subst. reflexivity.
      + intro Hu. discriminate.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. discriminate.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Heven_false_Z; lia.
    - destruct IHHscan as [IH1 IH0].
      split.
      + intro Hu. subst.
        rewrite IH1 by reflexivity.
        apply Hodd_reduce_Z; lia.
      + intro Hu. discriminate.
  }
  pre_process.
  right.
  repeat match goal with
  | H : ?x = ?y |- _ => subst x || subst y
  end.
  match goal with
  | Hemp : emp _ |- _ =>
      pose proof Hemp as Hemp';
      destruct Hemp' as [Hmem [Htok Hsts]];
      rewrite Sets_equiv_Sets_included in Htok, Hsts;
      destruct Htok as [Htok_empty Hempty_tok];
      destruct Hsts as [_ Hfull_sts]
  end.
  repeat split; try assumption.
  all: try (dump_pre_spatial; lia).
  unfold has_even_digit.
  match goal with
  | Hscan : odd_digit_scan_state ?value ?num 0 |- _ =>
      destruct (Hscan_sound value num 0 Hscan) as [_ Hstate0];
      exact (Hstate0 eq_refl)
  end.
  - apply Htok_empty.
  - apply Hempty_tok.
  - apply Hfull_sts.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 x_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  Exists (@nil Z).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat split; try lia; try reflexivity.
    unfold unique_digits_prefix.
    split; [lia | reflexivity].
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hfilter_app_true :
    forall l z,
      has_only_odd_digits_bool (Z.to_nat z) = true ->
      filter_odd_digits (l ++ z :: nil) = filter_odd_digits l ++ z :: nil).
  {
    intros l z Hz.
    induction l as [| a l IH]; simpl.
    - now rewrite Hz.
    - destruct (has_only_odd_digits_bool (Z.to_nat a)); simpl; rewrite IH by exact Hz; reflexivity.
  }
  Exists (output_l_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : ?x = ?y |- _ => subst x || subst y
    end.
    repeat split; try lia.
    + unfold unique_digits_prefix in *.
      destruct H10 as [Hrange Hprefix].
      split; [lia |].
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single i input_l 0) by lia.
      rewrite Hfilter_app_true by exact H0.
      now rewrite Hprefix.
    + rewrite Zlength_app, Zlength_cons, H11. simpl. lia.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hfilter_app_false :
    forall l z,
      has_only_odd_digits_bool (Z.to_nat z) = false ->
      filter_odd_digits (l ++ z :: nil) = filter_odd_digits l).
  {
    intros l z Hz.
    induction l as [| a l IH]; simpl.
    - now rewrite Hz.
    - destruct (has_only_odd_digits_bool (Z.to_nat a)); simpl; rewrite IH by exact Hz; reflexivity.
  }
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : ?x = ?y |- _ => subst x || subst y
    end.
    repeat split; try lia; try reflexivity.
    unfold unique_digits_prefix in *.
    destruct H10 as [Hrange Hprefix].
    split; [lia |].
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single i input_l 0) by lia.
    rewrite Hfilter_app_false by exact H0.
    exact Hprefix.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  assert (Hfilter_map :
    forall l, map Z.to_nat (filter_odd_digits l) = filter_odd_digits_nat (map Z.to_nat l)).
  {
    induction l as [| a l IH]; simpl; [reflexivity |].
    destruct (has_only_odd_digits_bool (Z.to_nat a)); simpl; now rewrite IH.
  }
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : ?x = ?y |- _ => subst x || subst y
    end.
    repeat split; try lia; try reflexivity.
    unfold problem_104_spec, unique_digits_impl.
    unfold unique_digits_prefix in H15.
    destruct H15 as [Hrange Hprefix].
    unfold sorted_int_list_by in H7.
    simpl in H7.
    specialize (H7 output_l_2 H8).
    assert (i = x_size_pre) by lia.
    subst i.
    rewrite Hprefix in H7.
    rewrite Hfilter_map in H7.
    exact H7.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  dump_pre_spatial.
  match goal with
  | Hpre : problem_104_pre ?l |- _ =>
      unfold problem_104_pre in Hpre;
      rewrite Forall_forall in Hpre;
      assert (Hin : In (Znth i input_l 0) input_l) by (apply Znth_In; lia);
      specialize (Hpre _ Hin);
      lia
  end.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_6_pure : p104_unique_digits_partial_solve_wit_6_pure.
Proof.
  pre_process.
  dump_pre_spatial.
  repeat split; lia.
Qed.
