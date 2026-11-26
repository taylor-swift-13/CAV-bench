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
From SimpleC.EE.CAV.verify_20260710_1449462577_p155_even_odd_count Require Import p155_even_odd_count_goal.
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
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : ?x = _ |- _ => is_var x; subst x
      end.
      unfold digit_count_state.
      repeat split; try lia.
      set (fuel := (Z.to_nat (Z.abs num_pre) + 1)%nat).
      exists fuel.
      assert (Hlen_bound_nat: forall fuel (x: Z), (length (c_digits_fuel fuel x) <= fuel)%nat).
      {
        intros fuel0.
        induction fuel0 as [| fuel0 IH]; intros x.
        - cbn [c_digits_fuel]. simpl. apply le_n.
        - cbn [c_digits_fuel]. destruct (Z.abs x =? 0) eqn:Hz.
          + apply Nat.le_0_l.
          + simpl. apply le_n_S. apply IH.
      }
      assert (Hlen_bound: forall fuel (x: Z), Zlength (c_digits_fuel fuel x) <= Z.of_nat fuel).
      {
        intros fuel0 x.
        rewrite Zlength_correct.
        apply Nat2Z.inj_le.
        apply Hlen_bound_nat.
      }
      split.
      * right.
        unfold fuel.
        rewrite Nat2Z.inj_add.
        rewrite Z2Nat.id by apply Z.abs_nonneg.
        lia.
      * split.
        -- unfold count_result_c, c_digits.
           assert (Hzabs_nonzero : Z.abs num_pre <> 0) by lia.
           destruct (Z.abs num_pre =? 0) eqn:Hz.
           ++ apply Z.eqb_eq in Hz. contradiction.
           ++ unfold fuel. reflexivity.
        -- specialize (Hlen_bound fuel (Z.abs num_pre)).
           unfold fuel in Hlen_bound.
           rewrite Nat2Z.inj_add in Hlen_bound.
           rewrite Z2Nat.id in Hlen_bound by apply Z.abs_nonneg.
           change (Zlength (c_digits_fuel (Z.to_nat (Z.abs num_pre) + 1)%nat
                    (Z.abs num_pre)) <= Z.abs num_pre + 1).
           exact Hlen_bound.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      repeat match goal with
      | H : ?x = _ |- _ => is_var x; subst x
      end.
      assert (Habs0 : Z.abs num_pre = 0) by lia.
      unfold digit_count_state.
      repeat split; try lia.
      exists 1%nat.
      split.
      * left. lia.
      * split.
        -- unfold count_result_c, c_digits.
           rewrite Habs0. simpl. reflexivity.
        -- rewrite Habs0. simpl. lia.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      apply Z.quot_pos.
      * lia.
      * lia.
    + dump_pre_spatial.
      assert (Hq : w ÷ 10 < w).
      { apply Z.quot_lt; [lia | lia]. }
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hstate : digit_count_state _ _ _ _ |- _ =>
          unfold digit_count_state in Hstate;
          destruct Hstate as [_ [_ [_ [fuel0 [Hfuel0 [_ Hbound0]]]]]]
      end.
      destruct fuel0 as [| fuel0].
      { destruct Hfuel0 as [Hw0 | Hlt]; lia. }
      assert (Habsw : Z.abs w = w) by (apply Z.abs_eq; lia).
      simpl in Hbound0.
      rewrite Habsw in Hbound0.
      destruct (w =? 0) eqn:Hw0.
      { apply Z.eqb_eq in Hw0. lia. }
      rewrite Zlength_cons in Hbound0.
      pose proof (Zlength_nonneg (c_digits_fuel fuel0 (w ÷ 10))) as Hlen_nonneg.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hstate : digit_count_state _ _ _ _ |- _ =>
          unfold digit_count_state in Hstate;
          destruct Hstate as [_ [_ [_ [fuel0 [Hfuel0 [Hcount0 Hbound0]]]]]]
      end.
      destruct fuel0 as [| fuel0].
      { destruct Hfuel0 as [Hw0 | Hlt]; lia. }
      assert (Habsw : Z.abs w = w) by (apply Z.abs_eq; lia).
      split.
      { apply Z.quot_pos; lia. }
      split.
      { lia. }
      split.
      { lia. }
      exists fuel0.
      split.
      * right.
        assert (Hq : w ÷ 10 < w).
        { apply Z.quot_lt; [lia | lia]. }
        destruct Hfuel0 as [Hw0 | Hlt].
        { lia. }
        rewrite Nat2Z.inj_succ in Hlt.
        lia.
      * split.
        -- simpl in Hcount0.
           rewrite Habsw in Hcount0.
           destruct (w =? 0) eqn:Hw0.
           { apply Z.eqb_eq in Hw0. lia. }
           assert (Hodd : ((w % 10) % 2 =? 1) = true).
           { apply Z.eqb_eq. lia. }
           replace (count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) n2 (n1 + 1))
             with (if ((w % 10) % 2 =? 1)
                   then count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) n2 (n1 + 1)
                   else count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) (n2 + 1) n1).
           2:{ rewrite Hodd. reflexivity. }
           exact Hcount0.
        -- simpl in Hbound0.
           rewrite Habsw in Hbound0.
           destruct (w =? 0) eqn:Hw0.
           { apply Z.eqb_eq in Hw0. lia. }
           rewrite Zlength_cons in Hbound0.
           lia.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      apply Z.quot_pos.
      * lia.
      * lia.
    + dump_pre_spatial.
      assert (Hq : w ÷ 10 < w).
      { apply Z.quot_lt; [lia | lia]. }
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hstate : digit_count_state _ _ _ _ |- _ =>
          unfold digit_count_state in Hstate;
          destruct Hstate as [_ [_ [_ [fuel0 [Hfuel0 [_ Hbound0]]]]]]
      end.
      destruct fuel0 as [| fuel0].
      { destruct Hfuel0 as [Hw0 | Hlt]; lia. }
      assert (Habsw : Z.abs w = w) by (apply Z.abs_eq; lia).
      simpl in Hbound0.
      rewrite Habsw in Hbound0.
      destruct (w =? 0) eqn:Hw0.
      { apply Z.eqb_eq in Hw0. lia. }
      rewrite Zlength_cons in Hbound0.
      pose proof (Zlength_nonneg (c_digits_fuel fuel0 (w ÷ 10))) as Hlen_nonneg.
      lia.
    + dump_pre_spatial.
      match goal with
      | Hstate : digit_count_state _ _ _ _ |- _ =>
          unfold digit_count_state in Hstate;
          destruct Hstate as [_ [_ [_ [fuel0 [Hfuel0 [Hcount0 Hbound0]]]]]]
      end.
      destruct fuel0 as [| fuel0].
      { destruct Hfuel0 as [Hw0 | Hlt]; lia. }
      assert (Habsw : Z.abs w = w) by (apply Z.abs_eq; lia).
      split.
      { apply Z.quot_pos; lia. }
      split.
      { lia. }
      split.
      { lia. }
      exists fuel0.
      split.
      * right.
        assert (Hq : w ÷ 10 < w).
        { apply Z.quot_lt; [lia | lia]. }
        destruct Hfuel0 as [Hw0 | Hlt].
        { lia. }
        rewrite Nat2Z.inj_succ in Hlt.
        lia.
      * split.
        -- simpl in Hcount0.
           rewrite Habsw in Hcount0.
           destruct (w =? 0) eqn:Hw0.
           { apply Z.eqb_eq in Hw0. lia. }
           assert (Heven : ((w % 10) % 2 =? 1) = false).
           { apply Z.eqb_neq. lia. }
           replace (count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) (n2 + 1) n1)
             with (if ((w % 10) % 2 =? 1)
                   then count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) n2 (n1 + 1)
                   else count_digits_c (c_digits_fuel fuel0 (w ÷ 10)) (n2 + 1) n1).
           2:{ rewrite Heven. reflexivity. }
           exact Hcount0.
        -- simpl in Hbound0.
           rewrite Habsw in Hbound0.
           destruct (w =? 0) eqn:Hw0.
           { apply Z.eqb_eq in Hw0. lia. }
           rewrite Zlength_cons in Hbound0.
           lia.
Qed. 

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  assert (Hw : w = 0) by lia.
  assert (Hfuel_zero_digits : forall fuel, c_digits_fuel fuel 0 = (@nil Z)).
  {
    intros [| fuel]; reflexivity.
  }
  assert (Hdigits_nonneg :
    forall fuel n digit, In digit (c_digits_fuel fuel n) -> 0 <= digit < 10).
  {
    induction fuel as [| fuel IH]; intros n digit Hin.
    - simpl in Hin. contradiction.
    - simpl in Hin.
      destruct (Z.abs n =? 0) eqn:Hz; [contradiction |].
      simpl in Hin.
      destruct Hin as [Hd | Hin].
      + subst digit.
        pose proof (Z.rem_bound_pos (Z.abs n) 10) as Hrem.
        lia.
      + apply IH in Hin.
        exact Hin.
  }
  assert (Hcount_digits_acc :
    forall digits even odd,
      (forall digit, In digit digits -> 0 <= digit < 10) ->
      count_digits_c digits (Z.of_nat even) (Z.of_nat odd) =
      let '(even', odd') := count_digits_acc digits (even, odd) in
      (Z.of_nat even', Z.of_nat odd')).
  {
    induction digits as [| digit digits IH]; intros even odd Hrange; simpl.
    - reflexivity.
    - assert (Hd_range : 0 <= digit < 10).
      { apply Hrange. left. reflexivity. }
      assert (Hrest : forall x, In x digits -> 0 <= x < 10).
      { intros x Hinx. apply Hrange. right. exact Hinx. }
      rewrite Z.rem_mod_nonneg by lia.
      rewrite <- Z.negb_odd.
      destruct (digit mod 2 =? 1) eqn:Hdodd; simpl.
      + assert (Hodd : Z.odd digit = true).
        {
          destruct (Z.odd digit) eqn:Hoddbool; [reflexivity |].
          pose proof (Zmod_odd digit) as Hmod.
          rewrite Hoddbool in Hmod.
          apply Z.eqb_eq in Hdodd.
          simpl in Hmod.
          lia.
        }
        rewrite Hodd. simpl.
        replace (Z.of_nat odd + 1) with (Z.of_nat (S odd)) by lia.
        rewrite IH by exact Hrest.
        reflexivity.
      + assert (Hodd : Z.odd digit = false).
        {
          destruct (Z.odd digit) eqn:Hoddbool; [| reflexivity].
          pose proof (Zmod_odd digit) as Hmod.
          rewrite Hoddbool in Hmod.
          apply Z.eqb_neq in Hdodd.
          simpl in Hmod.
          exfalso.
          apply Hdodd.
          lia.
        }
        rewrite Hodd. simpl.
        replace (Z.of_nat even + 1) with (Z.of_nat (S even)) by lia.
        rewrite IH by exact Hrest.
        reflexivity.
  }
  assert (Hdigits_eq :
    forall fuel n, 0 <= n -> c_digits_fuel fuel n = to_digits_fuel_nonzero fuel n).
  {
    induction fuel as [| fuel IH]; intros n Hn; simpl.
    - reflexivity.
    - rewrite Z.abs_eq by lia.
      destruct (n =? 0) eqn:Hz; [reflexivity |].
      rewrite Z.rem_mod_nonneg by lia.
      rewrite Z.quot_div_nonneg by lia.
      f_equal.
      apply IH.
      apply Z.div_pos; lia.
  }
  assert (Habsto_digits :
    forall fuel n, to_digits_fuel_nonzero fuel n = to_digits_fuel_nonzero fuel (Z.abs n)).
  {
    intros [| fuel] n; simpl; [reflexivity |].
    rewrite Z.abs_idemp.
    reflexivity.
  }
  assert (Hcount_result_spec :
    forall num0, count_result_c num0 =
      let '(even, odd) := even_odd_count_impl num0 in
      (Z.of_nat even, Z.of_nat odd)).
  {
    intro num0.
    unfold count_result_c, even_odd_count_impl.
    unfold c_digits, to_digits.
    destruct (Z.abs num0 =? 0) eqn:Hz.
    - simpl. reflexivity.
    - rewrite (Habsto_digits (Z.to_nat (Z.abs num0) + 1)%nat num0).
      rewrite (Hdigits_eq (Z.to_nat (Z.abs num0) + 1)%nat (Z.abs num0))
        by apply Z.abs_nonneg.
      change
        (count_digits_c
           (to_digits_fuel_nonzero (Z.to_nat (Z.abs num0) + 1)%nat (Z.abs num0))
           (Z.of_nat 0%nat) (Z.of_nat 0%nat) =
         (let
          '(even, odd) :=
            count_digits_acc
              (to_digits_fuel_nonzero (Z.to_nat (Z.abs num0) + 1)%nat (Z.abs num0))
              (0%nat, 0%nat)
          in (Z.of_nat even, Z.of_nat odd))).
      apply
        (Hcount_digits_acc
           (to_digits_fuel_nonzero (Z.to_nat (Z.abs num0) + 1)%nat (Z.abs num0))
           0%nat 0%nat).
      intros digit Hd.
      rewrite <- (Hdigits_eq (Z.to_nat (Z.abs num0) + 1)%nat (Z.abs num0)) in Hd
        by apply Z.abs_nonneg.
      eapply Hdigits_nonneg; eauto.
  }
  Exists (n2 :: n1 :: nil) 2 retval_2.
  split_pure_spatial.
  - cancel (&((retval)  # "<anonymous struct>" ->ₛ "data") # Ptr  |-> retval_2).
    cancel (&((retval)  # "<anonymous struct>" ->ₛ "size") # Int  |-> 2).
    unfold IntArray.full.
    cbn [store_array store_array_rec].
    replace (retval_2 + (0 + 1) * sizeof ( INT ))
      with (retval_2 + 1 * sizeof ( INT )) by lia.
    replace (retval_2 + 1 * sizeof ( INT ))
      with (retval_2 + sizeof ( INT )) by lia.
    cancel (((retval_2 + (0 * sizeof ( INT )))) # Int  |-> n2).
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hstate : digit_count_state _ _ _ _ |- _ =>
          unfold digit_count_state in Hstate;
          destruct Hstate as [_ [Hn2_nonneg [Hn1_nonneg [fuel [_ [Hcount0 _]]]]]]
      end.
      rewrite Hw in Hcount0.
      rewrite Hfuel_zero_digits in Hcount0.
      simpl in Hcount0.
      unfold problem_155_spec.
      destruct (even_odd_count_impl num_pre) as [even odd] eqn:Heoc.
      exists even, odd.
      pose proof (Hcount_result_spec num_pre) as Hspec.
      rewrite Heoc in Hspec.
      simpl in Hspec.
      rewrite <- Hcount0 in Hspec.
      inversion Hspec; subst.
      split.
      * reflexivity.
      * reflexivity.
Qed.
