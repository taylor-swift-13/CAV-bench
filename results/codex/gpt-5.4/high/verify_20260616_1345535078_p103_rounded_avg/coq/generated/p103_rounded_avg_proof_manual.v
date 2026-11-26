Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Arith.Wf_nat.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_1345535078_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p103_rounded_avg.
Require Import base_conversion_lib.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Proof.
  pre_process_default.
  prop_apply (valid_store_int (&("digits")) digits).
  Intros.
  split_pures.
  - dump_pre_spatial.
    unfold binary_count_state, base_count_state, avg_103 in H10.
    destruct H10 as [_ [_ Hcount]].
    assert (forall x: Z, 0 < x -> Zlength (base_digits_pos x 2) <= x) as Hlen_le.
    {
      intro x0.
      pattern x0.
      apply (well_founded_induction (well_founded_ltof Z Z.to_nat)).
      clear x0.
      intros x0 IH Hx0.
      unfold base_digits_pos.
      destruct ((x0 <=? 0)%Z) eqn:Hx0_nonpos.
      { apply Z.leb_le in Hx0_nonpos. lia. }
      rewrite base_digits_equation.
      change ((2 <=? 1)%Z) with false.
      rewrite Hx0_nonpos.
      destruct ((x0 <? 2)%Z) eqn:Hx0_lt2.
      - cbn. lia.
      - rewrite Zlength_app_cons.
        assert (1 <= x0 / 2) as Hdiv1 by (apply Z.div_le_lower_bound; lia).
        assert (0 < x0 / 2) as Hdivpos by lia.
        assert (x0 / 2 < x0) as Hdivlt by (apply Z.div_lt; lia).
        assert ((Z.to_nat (x0 / 2) < Z.to_nat x0)%nat) as Hlt.
        { apply Z2Nat.inj_lt; lia. }
        specialize (IH (x0 / 2) Hlt Hdivpos).
        assert (base_digits_pos (x0 / 2) 2 = base_digits (x0 / 2) 2) as Hpos_eq.
        {
          unfold base_digits_pos.
          destruct (((x0 / 2) <=? 0)%Z) eqn:Hq.
          - apply Z.leb_le in Hq. lia.
          - reflexivity.
        }
        rewrite Hpos_eq in IH.
        lia.
    }
    assert (forall x: Z, 0 < x -> 1 <= Zlength (base_digits_pos x 2)) as Hlen_pos.
    {
      intros x0 Hx0.
      unfold base_digits_pos.
      destruct ((x0 <=? 0)%Z) eqn:Hx0_nonpos.
      { apply Z.leb_le in Hx0_nonpos. lia. }
      rewrite base_digits_equation.
      change ((2 <=? 1)%Z) with false.
      rewrite Hx0_nonpos.
      destruct ((x0 <? 2)%Z) eqn:Hx0_lt2.
      - cbn. lia.
      - rewrite Zlength_app_cons.
        pose proof (Zlength_nonneg (base_digits (x0 / 2) 2)).
        lia.
    }
    assert (avg_103 n_pre m_pre <= n_pre + m_pre) as Havg_le.
    {
      unfold avg_103.
      apply Z.div_le_upper_bound.
      all: lia.
    }
    assert (avg_103 n_pre m_pre < INT_MAX) as Havg_lt by lia.
    assert (digits + 1 <= Zlength (base_digits_pos (avg_103 n_pre m_pre) 2)) as Hdigits_bound.
    {
      assert (1 <= Zlength (base_digits_pos t 2)) as Ht_len.
      { apply Hlen_pos. lia. }
      unfold avg_103.
      lia.
    }
    pose proof (Hlen_le (avg_103 n_pre m_pre) H7) as Horig_len.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Proof.
  pre_process_default.
  prop_apply (valid_store_int (&("digits")) digits).
  Intros.
  split_pures.
  - dump_pre_spatial.
    subst total i out t.
    unfold binary_count_state, base_count_state, avg_103 in H12.
    destruct H12 as [_ [_ Hcount]].
    assert (forall x: Z, 0 < x -> Zlength (base_digits_pos x 2) <= x) as Hlen_le.
    {
      intro x0.
      pattern x0.
      apply (well_founded_induction (well_founded_ltof Z Z.to_nat)).
      clear x0.
      intros x0 IH Hx0.
      unfold base_digits_pos.
      destruct ((x0 <=? 0)%Z) eqn:Hx0_nonpos.
      { apply Z.leb_le in Hx0_nonpos. lia. }
      rewrite base_digits_equation.
      change ((2 <=? 1)%Z) with false.
      rewrite Hx0_nonpos.
      destruct ((x0 <? 2)%Z) eqn:Hx0_lt2.
      - cbn. lia.
      - rewrite Zlength_app_cons.
        assert (1 <= x0 / 2) as Hdiv1 by (apply Z.div_le_lower_bound; lia).
        assert (0 < x0 / 2) as Hdivpos by lia.
        assert (x0 / 2 < x0) as Hdivlt by (apply Z.div_lt; lia).
        assert ((Z.to_nat (x0 / 2) < Z.to_nat x0)%nat) as Hlt.
        { apply Z2Nat.inj_lt; lia. }
        specialize (IH (x0 / 2) Hlt Hdivpos).
        assert (base_digits_pos (x0 / 2) 2 = base_digits (x0 / 2) 2) as Hpos_eq.
        {
          unfold base_digits_pos.
          destruct (((x0 / 2) <=? 0)%Z) eqn:Hq.
          - apply Z.leb_le in Hq. lia.
          - reflexivity.
        }
        rewrite Hpos_eq in IH.
        lia.
    }
    assert (avg_103 n m <= n + m) as Havg_le.
    {
      unfold avg_103.
      apply Z.div_le_upper_bound.
      all: lia.
    }
    assert (avg_103 n m < INT_MAX) as Havg_lt by lia.
    assert (digits = Zlength (base_digits_pos (avg_103 n m) 2)) as Hdigits_eq.
    {
      cbv [base_digits_pos] in Hcount |- *.
      cbn in Hcount |- *.
      unfold avg_103 in Hcount |- *.
      assert ((((n + m) / 2) <=? 0)%Z = false) as Havg_pos.
      { apply Z.leb_gt. lia. }
      rewrite Havg_pos in Hcount |- *.
      cbn in Hcount |- *.
      lia.
    }
    pose proof (Hlen_le (avg_103 n m) H5) as Horig_len.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: try (dump_pre_spatial; unfold problem_103_pre in *; try lia).
    + dump_pre_spatial.
      unfold avg_103.
      apply Z.div_str_pos.
      lia.
    + dump_pre_spatial.
      unfold avg_103.
      lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_6 : p103_rounded_avg_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_7 : p103_rounded_avg_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_8 : p103_rounded_avg_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_9 : p103_rounded_avg_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_10 : p103_rounded_avg_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_11 : p103_rounded_avg_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_12_1 : p103_rounded_avg_entail_wit_12_1.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_entail_wit_12_2 : p103_rounded_avg_entail_wit_12_2.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_return_wit_1 : p103_rounded_avg_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Proof. Admitted. 
