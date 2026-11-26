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
From SimpleC.EE.CAV.proof_20260626_00595822823_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  unfold p155_even_odd_count_entail_wit_1_1.
  intros.
  Intros_p Hneq.
  Intros_p Heq.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Hbound.
  cancel.
  assert (Hdcs : digit_count_state num_pre retval 0 0).
  {
    unfold digit_count_state, count_result_c, c_digits, problem_155_pre, Zabs in *.
    rewrite Heq in *.
    assert (Hfuel_len : forall fuel n, Zlength (c_digits_fuel fuel n) <= Z.of_nat fuel).
    {
      induction fuel; intros n; simpl.
      - rewrite Zlength_correct; simpl; lia.
      - destruct (Z.abs n =? 0); simpl.
        + rewrite Zlength_correct; simpl; lia.
        + specialize (IHfuel (n ÷ 10)).
          rewrite Zlength_correct in IHfuel |- *.
          simpl in IHfuel |- *.
          rewrite !Nat2Z.inj_succ.
          simpl.
          lia.
    }
    exists (Z.to_nat (Z.abs num_pre) + 1)%nat.
    assert (Hnz : Z.abs num_pre <> 0).
    {
      intro Hz.
      apply Hneq.
      rewrite Heq.
      exact Hz.
    }
    rewrite Z.eqb_neq by exact Hnz.
    split.
    - right.
      rewrite Nat2Z.inj_add.
      simpl.
      rewrite Z2Nat.id by apply Z.abs_nonneg.
      lia.
    - split.
      + reflexivity.
      + eapply Z.le_trans.
        * apply Hfuel_len.
        * rewrite Nat2Z.inj_add.
          simpl.
          rewrite Z2Nat.id by apply Z.abs_nonneg.
          lia.
  }
  entailer!.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  unfold p155_even_odd_count_entail_wit_1_2.
  intros.
  Intros_p Hzero.
  Intros_p Heq.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Hbound.
  cancel.
  assert (Hdcs : digit_count_state num_pre retval 1 0).
  {
    unfold digit_count_state, count_result_c, c_digits, problem_155_pre, Zabs in *.
    rewrite Hzero, Heq in *.
    exists 1%nat.
    rewrite Z.eqb_refl.
    split.
    - left; reflexivity.
    - split.
      + simpl.
        reflexivity.
      + simpl.
        lia.
  }
  entailer!.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2 : p155_even_odd_count_entail_wit_2.
Proof.
  unfold p155_even_odd_count_entail_wit_2.
  intros.
  Intros_p Hpar.
  Intros_p Hwpos.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Habsb.
  Intros_p Hwlo.
  Intros_p Hwhi.
  Intros_p Hn1lo.
  Intros_p Hn1hi.
  Intros_p Hn2lo.
  Intros_p Hn2hi.
  Intros_p Hstate.
  cancel.
  destruct Hstate as (fuel & Hfuel_bound & Hcount & Hlen).
  assert (Hfuel_pos : (0 < fuel)%nat).
  {
    destruct fuel; simpl in Hfuel_bound; lia.
  }
  destruct fuel as [| fuel']; [lia|].
  assert (Hdcs : digit_count_state num_pre (w ÷ 10) n2 (n1 + 1)).
  {
    unfold digit_count_state.
    exists fuel'.
    assert (Hw_div_nonneg : 0 <= w ÷ 10).
    {
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    }
    split.
    - destruct (Z.eq_dec (w ÷ 10) 0).
      + left; lia.
      + right.
        assert (Hwlt : w < Z.of_nat (S fuel')) by exact Hfuel_bound.
        assert (Hwle : w <= Z.of_nat fuel') by lia.
        assert (Hdivlt : w ÷ 10 < w).
        {
          rewrite Z.quot_div_nonneg by lia.
          assert (0 < w / 10 < w \/ w / 10 = 0) by nia.
          nia.
        }
        lia.
    - split.
      + simpl in Hcount.
        rewrite Z.abs_eq in Hcount by lia.
        rewrite Z.eqb_neq in Hcount by lia.
        rewrite Hpar in Hcount.
        simpl in Hcount.
        exact Hcount.
      + simpl in Hlen.
        lia.
  }
  entailer!.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_3 : p155_even_odd_count_entail_wit_3.
Proof.
  unfold p155_even_odd_count_entail_wit_3.
  intros.
  Intros_p Hpar.
  Intros_p Hwpos.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Habsb.
  Intros_p Hwlo.
  Intros_p Hwhi.
  Intros_p Hn1lo.
  Intros_p Hn1hi.
  Intros_p Hn2lo.
  Intros_p Hn2hi.
  Intros_p Hstate.
  cancel.
  destruct Hstate as (fuel & Hfuel_bound & Hcount & Hlen).
  assert (Hfuel_pos : (0 < fuel)%nat).
  {
    destruct fuel; simpl in Hfuel_bound; lia.
  }
  destruct fuel as [| fuel']; [lia|].
  assert (Hdcs : digit_count_state num_pre (w ÷ 10) (n2 + 1) n1).
  {
    unfold digit_count_state.
    exists fuel'.
    assert (Hw_div_nonneg : 0 <= w ÷ 10).
    {
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    }
    split.
    - destruct (Z.eq_dec (w ÷ 10) 0).
      + left; lia.
      + right.
        assert (Hwlt : w < Z.of_nat (S fuel')) by exact Hfuel_bound.
        assert (Hwle : w <= Z.of_nat fuel') by lia.
        assert (Hdivlt : w ÷ 10 < w).
        {
          rewrite Z.quot_div_nonneg by lia.
          assert (0 < w / 10 < w \/ w / 10 = 0) by nia.
          nia.
        }
        lia.
    - split.
      + simpl in Hcount.
        rewrite Z.abs_eq in Hcount by lia.
        rewrite Z.eqb_neq in Hcount by lia.
        destruct (Z.eqb (w mod 2) 1) eqn:Heq.
        * apply Z.eqb_eq in Heq.
          rewrite Z.rem_mod_nonneg in Hpar by lia.
          contradiction.
        * exact Hcount.
      + simpl in Hlen.
        lia.
  }
  entailer!.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_4_1 : p155_even_odd_count_entail_wit_4_1.
Proof.
  unfold p155_even_odd_count_entail_wit_4_1.
  intros.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Habsb.
  Intros_p Hwpos.
  Intros_p Hwhi.
  Intros_p Hd.
  Intros_p Hn1lo.
  Intros_p Hn1hi.
  Intros_p Hn2lo.
  Intros_p Hn2hi.
  Intros_p Hstate.
  cancel.
  entailer!.
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_4_2 : p155_even_odd_count_entail_wit_4_2.
Proof.
  unfold p155_even_odd_count_entail_wit_4_2.
  intros.
  Intros_p Hmin.
  Intros_p Hmax.
  Intros_p Habsb.
  Intros_p Hwpos.
  Intros_p Hwhi.
  Intros_p Hd.
  Intros_p Hn1lo.
  Intros_p Hn1hi.
  Intros_p Hn2lo.
  Intros_p Hn2hi.
  Intros_p Hstate.
  cancel.
  entailer!.
  rewrite Z.quot_div_nonneg by lia.
  lia.
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  unfold p155_even_odd_count_return_wit_1.
  intros.
  pre_process.
  assert (Hw0 : w = 0) by lia.
  subst w.
  destruct H11 as (fuel & _ & Hcount & _).
  simpl in Hcount.
  assert (Hcount_res : count_result_c num_pre = (n2, n1)) by exact (eq_sym Hcount).
  exists (n2 :: n1 :: nil), 2, retval_2.
  split_pure_spatial.
  - cancel (((retval_2 + (1 * sizeof(INT)))) # Int |-> n1).
    cancel (((retval_2 + (0 * sizeof(INT)))) # Int |-> n2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - entailer!.
    unfold problem_155_spec.
    assert (Hdigits_nonneg :
      forall fuel n, 0 <= n -> Forall (fun d => 0 <= d) (c_digits_fuel fuel n)).
    {
      induction fuel; intros n Hn; simpl.
      - constructor.
      - rewrite Z.abs_eq by lia.
        destruct (Z.eqb_spec n 0).
        + constructor.
        + constructor.
          * rewrite Z.rem_mod_nonneg by lia.
            apply Z.mod_pos_bound.
            lia.
          * apply IHfuel.
            rewrite Z.quot_div_nonneg by lia.
            apply Z.div_pos; lia.
    }
    assert (Hcount_bridge :
      forall digits even odd,
        Forall (fun d => 0 <= d) digits ->
        count_digits_c digits (Z.of_nat even) (Z.of_nat odd) =
        let '(e, o) := count_digits_acc digits (even, odd) in (Z.of_nat e, Z.of_nat o)).
    {
      induction digits as [|d digits IH]; intros even odd HForall; simpl.
      - reflexivity.
      - inversion HForall as [|? ? Hd_nonneg Hdigits_nonneg']; subst.
        rewrite Z.rem_mod_nonneg by lia.
        rewrite Zmod_even.
        destruct (Z.even d) eqn:Hd_even; simpl; rewrite IH by exact Hdigits_nonneg'; reflexivity.
    }
    assert (Hdigits_eq :
      forall fuel n, 0 <= n -> to_digits_fuel_nonzero fuel n = c_digits_fuel fuel n).
    {
      induction fuel; intros n Hn; simpl.
      - reflexivity.
      - rewrite Z.abs_eq by lia.
        destruct (Z.eqb_spec n 0).
        + reflexivity.
        + rewrite Z.rem_mod_nonneg by lia.
          rewrite Z.quot_div_nonneg by lia.
          f_equal.
          apply IHfuel.
          apply Z.div_pos; lia.
    }
    assert (Hto_digits_eq : to_digits num_pre = c_digits num_pre).
    {
      unfold to_digits, c_digits.
      destruct (Z.eqb_spec (Z.abs num_pre) 0).
      - reflexivity.
      - apply Hdigits_eq.
        apply Z.abs_nonneg.
    }
    exists (Z.to_nat n2), (Z.to_nat n1).
    split.
    + rewrite Z2Nat.id by lia.
      rewrite Z2Nat.id by lia.
      reflexivity.
    + unfold even_odd_count_impl, count_result_c in *.
      rewrite Hto_digits_eq in *.
      pose proof (Hcount_bridge (c_digits num_pre) 0%nat 0%nat).
      simpl in H.
      assert (Hnonneg_digits : Forall (fun d => 0 <= d) (c_digits num_pre)).
      {
        unfold c_digits.
        destruct (Z.eqb_spec (Z.abs num_pre) 0).
        - constructor; [lia|constructor].
        - apply Hdigits_nonneg.
          apply Z.abs_nonneg.
      }
      specialize (H Hnonneg_digits).
      destruct (count_digits_acc (c_digits num_pre) (0%nat, 0%nat)) as [even odd] eqn:Himpl.
      simpl in H.
      rewrite Himpl in H.
      rewrite Hcount_res in H.
      inversion H.
      subst even odd.
      rewrite Z2Nat.id by lia.
      rewrite Z2Nat.id by lia.
      reflexivity.
Qed.
