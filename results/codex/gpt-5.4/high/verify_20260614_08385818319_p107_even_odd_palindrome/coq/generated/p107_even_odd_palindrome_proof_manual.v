Require Import Coq.ZArith.ZArith.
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
From SimpleC.EE.CAV.verify_20260614_08385818319_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process.
  match goal with
  | H : pal_reverse_loop_state _ _ _ |- _ =>
      unfold pal_reverse_loop_state in H;
      destruct H as [_ [fuel [Ht [Hstage [Hlt _]]]]]
  end.
  destruct Hstage as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]];
    subst fuel; simpl in Hlt.
  - subst r.
    pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
    destruct Hmod as [Hmod_lo Hmod_hi].
    split_pures.
    + dump_pre_spatial.
      ring_simplify.
      apply Z.lt_le_incl in Hmod_hi.
      eapply Z.le_trans; [exact Hmod_hi | lia].
    + dump_pre_spatial.
      ring_simplify.
      eapply Z.le_trans with (m := 0); [lia | exact Hmod_lo].
  - pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
    destruct Hr as [Hrlo Hrhi].
    destruct Hmod as [Hmod_lo Hmod_hi].
    split_pures.
    + dump_pre_spatial.
      ring_simplify.
      lia.
    + dump_pre_spatial.
      ring_simplify.
      lia.
  - pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
    destruct Hr as [Hrlo Hrhi].
    destruct Hmod as [Hmod_lo Hmod_hi].
    split_pures.
    + dump_pre_spatial.
      ring_simplify.
      lia.
    + dump_pre_spatial.
      ring_simplify.
      lia.
  - pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
    destruct Hr as [Hrlo Hrhi].
    destruct Hmod as [Hmod_lo Hmod_hi].
    split_pures.
    + dump_pre_spatial.
      ring_simplify.
      lia.
    + dump_pre_spatial.
      ring_simplify.
      lia.
  - split_pures.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  match goal with
  | H : pal_reverse_loop_state _ _ _ |- _ =>
      unfold pal_reverse_loop_state in H;
      destruct H as [_ [fuel [Ht [Hstage [Hlt _]]]]]
  end.
  destruct Hstage as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]];
    subst fuel; simpl in Hlt.
  - subst r.
    pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
    destruct Hmod as [Hmod_lo Hmod_hi].
    split_pures.
    + dump_pre_spatial.
      ring_simplify.
      lia.
    + dump_pre_spatial.
      ring_simplify.
      lia.
  - split_pures.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
  - split_pures.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
  - split_pures.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
  - split_pures.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
    + dump_pre_spatial.
      destruct Hr as [Hrlo Hrhi].
      ring_simplify.
      lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  subst x_pre.
  split_pure_spatial.
  - cancel ((( &( "x" ) )) # Int  |-> x0).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state.
      split; [lia |].
      exists 4%nat.
      split; [lia |].
      split.
      * left. split; reflexivity.
      * split; [lia |].
        simpl.
        replace (x0 >? 0) with true by (symmetry; apply Z.gtb_lt; lia).
        reflexivity.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state in H2 |- *.
      destruct H2 as [_ [fuel [Ht [Hstage [Hrev_bound Hrev]]]]].
      split; [lia |].
      destruct Hstage as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]];
        subst fuel.
      * exists 3%nat.
        split.
        -- split.
           ++ apply Z.quot_le_lower_bound; lia.
           ++ assert (Htdiv : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right. left.
              split; [reflexivity |].
              subst r.
              pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
              lia.
           ++ split.
              ** assert (Htdiv : t ÷ 10 < 10 ^ 3) by (apply Z.quot_lt_upper_bound; lia).
                 simpl in Htdiv. exact Htdiv.
              ** assert (Hstep :
                   reverse_digits_loop 3 (t ÷ 10) (r * 10 + t % 10) =
                   reverse_digits_loop 4 t r).
                 { subst r.
                   change
                     (reverse_digits_loop 3 (t ÷ 10) (0 * 10 + t % 10) =
                      (if t >? 0 then reverse_digits_loop 3 (t / 10) (0 * 10 + t mod 10) else 0)).
                   replace (t >? 0) with true by (symmetry; apply Z.gtb_lt; lia).
                   replace (t ÷ 10) with (t / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
                   replace (t % 10) with (t mod 10) by (symmetry; apply Z.rem_mod_nonneg; lia).
                   reflexivity. }
                 rewrite Hstep.
                 exact Hrev.
      * exists 2%nat.
        split.
        -- split.
           ++ apply Z.quot_le_lower_bound; lia.
           ++ assert (Htdiv : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right. right. left.
              split; [reflexivity |].
              pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
              lia.
           ++ split.
              ** assert (Htdiv : t ÷ 10 < 10 ^ 2) by (apply Z.quot_lt_upper_bound; lia).
                 simpl in Htdiv. exact Htdiv.
              ** assert (Hstep :
                   reverse_digits_loop 2 (t ÷ 10) (r * 10 + t % 10) =
                   reverse_digits_loop 3 t r).
                 { change
                     (reverse_digits_loop 2 (t ÷ 10) (r * 10 + t % 10) =
                      (if t >? 0 then reverse_digits_loop 2 (t / 10) (r * 10 + t mod 10) else r)).
                   replace (t >? 0) with true by (symmetry; apply Z.gtb_lt; lia).
                   replace (t ÷ 10) with (t / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
                   replace (t % 10) with (t mod 10) by (symmetry; apply Z.rem_mod_nonneg; lia).
                   reflexivity. }
                 rewrite Hstep.
                 exact Hrev.
      * exists 1%nat.
        split.
        -- split.
           ++ apply Z.quot_le_lower_bound; lia.
           ++ assert (Htdiv : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right. right. right. left.
              split; [reflexivity |].
              pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
              lia.
           ++ split.
              ** assert (Htdiv : t ÷ 10 < 10 ^ 1) by (apply Z.quot_lt_upper_bound; lia).
                 simpl in Htdiv. exact Htdiv.
              ** assert (Hstep :
                   reverse_digits_loop 1 (t ÷ 10) (r * 10 + t % 10) =
                   reverse_digits_loop 2 t r).
                 { change
                     (reverse_digits_loop 1 (t ÷ 10) (r * 10 + t % 10) =
                      (if t >? 0 then reverse_digits_loop 1 (t / 10) (r * 10 + t mod 10) else r)).
                   replace (t >? 0) with true by (symmetry; apply Z.gtb_lt; lia).
                   replace (t ÷ 10) with (t / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
                   replace (t % 10) with (t mod 10) by (symmetry; apply Z.rem_mod_nonneg; lia).
                   reflexivity. }
                 rewrite Hstep.
                 exact Hrev.
      * exists 0%nat.
        split.
        -- split.
           ++ apply Z.quot_le_lower_bound; lia.
           ++ assert (Htdiv : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right. right. right. right.
              split; [reflexivity |].
              pose proof (Z.rem_bound_pos t 10 ltac:(lia) ltac:(lia)) as Hmod.
              lia.
           ++ split.
              ** simpl.
                 assert (Htdiv : t ÷ 10 < 1) by (apply Z.quot_lt_upper_bound; lia).
                 exact Htdiv.
              ** assert (Hstep :
                   reverse_digits_loop 0 (t ÷ 10) (r * 10 + t % 10) =
                   reverse_digits_loop 1 t r).
                 { change
                     (reverse_digits_loop 0 (t ÷ 10) (r * 10 + t % 10) =
                      (if t >? 0 then reverse_digits_loop 0 (t / 10) (r * 10 + t mod 10) else r)).
                   replace (t >? 0) with true by (symmetry; apply Z.gtb_lt; lia).
                   replace (t ÷ 10) with (t / 10) by (symmetry; apply Z.quot_div_nonneg; lia).
                   replace (t % 10) with (t mod 10) by (symmetry; apply Z.rem_mod_nonneg; lia).
                   reflexivity. }
                 rewrite Hstep.
                 exact Hrev.
      * simpl in Hrev_bound.
        lia.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold pal_reverse_loop_state in H3.
    destruct H3 as [_ [fuel [Ht [_ [_ Hrev]]]]].
    assert (Ht0 : t = 0) by lia.
    subst t.
    destruct fuel as [| fuel].
    + simpl in Hrev.
      subst r.
      assert (Hpal : reverse_digits_loop 4 x0 0 = x0).
      { symmetry. exact Hrev. }
      unfold is_pal_model, is_palindrome.
      replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite Hpal.
      rewrite Z.eqb_refl.
      reflexivity.
    + simpl in Hrev.
      replace (0 >? 0) with false in Hrev by reflexivity.
      subst r.
      assert (Hpal : reverse_digits_loop 4 x0 0 = x0).
      { symmetry. exact Hrev. }
      unfold is_pal_model, is_palindrome.
      replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite Hpal.
      rewrite Z.eqb_refl.
      reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold pal_reverse_loop_state in H3.
    destruct H3 as [_ [fuel [Ht [_ [_ Hrev]]]]].
    assert (Ht0 : t = 0) by lia.
    subst t.
    destruct fuel as [| fuel].
    + simpl in Hrev.
      assert (Hneq : reverse_digits_loop 4 x0 0 <> x0).
      { intro Heq'.
        apply H.
        rewrite Hrev.
        exact Heq'. }
      unfold is_pal_model, is_palindrome.
      replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (reverse_digits_loop 4 x0 0 =? x0) eqn:Heq.
      * apply Z.eqb_eq in Heq.
        contradiction.
      * reflexivity.
    + simpl in Hrev.
      replace (0 >? 0) with false in Hrev by reflexivity.
      assert (Hneq : reverse_digits_loop 4 x0 0 <> x0).
      { intro Heq'.
        apply H.
        rewrite Hrev.
        exact Heq'. }
      unfold is_pal_model, is_palindrome.
      replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (reverse_digits_loop 4 x0 0 =? x0) eqn:Heq.
      * apply Z.eqb_eq in Heq.
        contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> n0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
      simpl.
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof.
  pre_process.
  assert (Hodd_nat : forall k, 0 <= count_odd_pal_upto_nat k <= Z.of_nat k).
  { intros k.
    induction k as [|k IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      remember
        (andb (is_palindrome (Z.pos (Pos.of_succ_nat k)))
              (negb (is_even (Z.pos (Pos.of_succ_nat k))))) as b eqn:Hb.
      destruct b; simpl.
      + change (Z.of_nat (S k)) with (Z.of_nat k + 1). lia.
      + change (Z.of_nat (S k)) with (Z.of_nat k + 1). lia. }
  match goal with
  | Hprefix : pal_count_prefix _ _ _ _ |- _ =>
      unfold pal_count_prefix in Hprefix;
      destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
  end.
  assert (Hbound : 0 <= num1 <= i - 1).
  { rewrite Hodd.
    unfold count_odd_pal_upto.
    pose proof (Hodd_nat (Z.to_nat (i - 1))) as Hb.
    rewrite Z2Nat.id in Hb by lia.
    exact Hb. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof.
  pre_process.
  assert (Heven_nat : forall k, 0 <= count_even_pal_upto_nat k <= Z.of_nat k).
  { intros k.
    induction k as [|k IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      remember
        (andb (is_palindrome (Z.pos (Pos.of_succ_nat k)))
              (is_even (Z.pos (Pos.of_succ_nat k)))) as b eqn:Hb.
      destruct b; simpl.
      + change (Z.of_nat (S k)) with (Z.of_nat k + 1). lia.
      + change (Z.of_nat (S k)) with (Z.of_nat k + 1). lia. }
  match goal with
  | Hprefix : pal_count_prefix _ _ _ _ |- _ =>
      unfold pal_count_prefix in Hprefix;
      destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
  end.
  assert (Hbound : 0 <= num2 <= i - 1).
  { rewrite Heven.
    unfold count_even_pal_upto.
    pose proof (Heven_nat (Z.to_nat (i - 1))) as Hb.
    rewrite Z2Nat.id in Hb by lia.
    exact Hb. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_2_aux :
  p107_even_odd_palindrome_partial_solve_wit_2_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_3_aux :
  p107_even_odd_palindrome_partial_solve_wit_3_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_4_aux :
  p107_even_odd_palindrome_partial_solve_wit_4_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_5_aux :
  p107_even_odd_palindrome_partial_solve_wit_5_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_6_aux :
  p107_even_odd_palindrome_partial_solve_wit_6_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 :
  p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
  { replace (S (Z.to_nat (i - 1))) with ((Z.to_nat (i - 1) + 1)%nat) by lia.
    replace 1%nat with (Z.to_nat 1) by reflexivity.
    rewrite <- Z2Nat.inj_add by lia.
    replace (i - 1 + 1) with i by lia.
    reflexivity. }
  assert (Hi_pos : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i).
  { change (Z.of_nat (S (Z.to_nat (i - 1))) = i).
    rewrite <- Hi_nat.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  assert (HisPal : is_palindrome i = true).
  { match goal with
    | Hmodel : retval_2 = is_pal_model i, Hnz : retval_2 <> 0 |- _ =>
        unfold is_pal_model in Hmodel;
        destruct (is_palindrome i) eqn:Hp; simpl in Hmodel;
          [reflexivity | exfalso; apply Hnz; exact Hmodel]
    end. }
  assert (Heveni : is_even i = true).
  { unfold is_even.
    replace (i mod 2) with (i % 2) by (apply Z.rem_mod_nonneg; lia).
    match goal with
    | Hmod : i % 2 = 0 |- _ => rewrite Hmod; reflexivity
    end. }
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
          unfold pal_count_prefix in Hprefix;
          destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
      end.
      unfold pal_count_prefix.
      split.
      * replace ((i + 1) - 1) with i by lia. lia.
      * split.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Heven.
           unfold count_even_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HisPal, Heveni.
           simpl.
           lia.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Hodd.
           unfold count_odd_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HisPal, Heveni.
           simpl.
           ring_simplify.
           reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 :
  p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
  { replace (S (Z.to_nat (i - 1))) with ((Z.to_nat (i - 1) + 1)%nat) by lia.
    replace 1%nat with (Z.to_nat 1) by reflexivity.
    rewrite <- Z2Nat.inj_add by lia.
    replace (i - 1 + 1) with i by lia.
    reflexivity. }
  assert (Hi_pos : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i).
  { change (Z.of_nat (S (Z.to_nat (i - 1))) = i).
    rewrite <- Hi_nat.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  assert (HnotPal : is_palindrome i = false).
  { match goal with
    | Hzero : retval_2 = 0, Hmodel : retval_2 = is_pal_model i |- _ =>
        rewrite Hzero in Hmodel;
        unfold is_pal_model in Hmodel;
        destruct (is_palindrome i) eqn:Hp; simpl in Hmodel;
          [discriminate | reflexivity]
    end. }
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
          unfold pal_count_prefix in Hprefix;
          destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
      end.
      unfold pal_count_prefix.
      split.
      * replace ((i + 1) - 1) with i by lia. lia.
      * split.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Heven.
           unfold count_even_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HnotPal.
           simpl.
           lia.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Hodd.
           unfold count_odd_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HnotPal.
           simpl.
           lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 :
  p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      exfalso.
      pose proof (Z.rem_bound_pos i 2 ltac:(lia) ltac:(lia)) as [Hrem_lo Hrem_hi].
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 :
  p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
  { replace (S (Z.to_nat (i - 1))) with ((Z.to_nat (i - 1) + 1)%nat) by lia.
    replace 1%nat with (Z.to_nat 1) by reflexivity.
    rewrite <- Z2Nat.inj_add by lia.
    replace (i - 1 + 1) with i by lia.
    reflexivity. }
  assert (Hi_pos : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i).
  { change (Z.of_nat (S (Z.to_nat (i - 1))) = i).
    rewrite <- Hi_nat.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  assert (HisPal : is_palindrome i = true).
  { match goal with
    | Hmodel : retval_2 = is_pal_model i, Hnz : retval_2 <> 0 |- _ =>
        unfold is_pal_model in Hmodel;
        destruct (is_palindrome i) eqn:Hp; simpl in Hmodel;
          [reflexivity | exfalso; apply Hnz; exact Hmodel]
    end. }
  assert (Hoddi : is_even i = false).
  { unfold is_even.
    replace (i mod 2) with (i % 2) by (apply Z.rem_mod_nonneg; lia).
    match goal with
    | Hmod : i % 2 = 1 |- _ => rewrite Hmod; reflexivity
    end. }
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
          unfold pal_count_prefix in Hprefix;
          destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
      end.
      unfold pal_count_prefix.
      split.
      * replace ((i + 1) - 1) with i by lia. lia.
      * split.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Heven.
           unfold count_even_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HisPal, Hoddi.
           simpl.
           lia.
        -- replace ((i + 1) - 1) with i by lia.
           rewrite Hodd.
           unfold count_odd_pal_upto.
           rewrite Hi_nat.
           simpl.
           rewrite Hi_pos.
           rewrite HisPal, Hoddi.
           simpl.
           reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 :
  p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists (num2 :: num1 :: nil) 2 retval.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2).
    sep_apply (IntArray.seg_single retval 1 num1).
    sep_apply (IntArray.seg_single retval 0 num2).
    sep_apply (IntArray.seg_merge_to_seg retval 0 1 2 (num2 :: nil) (num1 :: nil)).
    + sep_apply (IntArray.seg_to_full retval 0 2 (num2 :: num1 :: nil)).
      replace (retval + 0 * sizeof ( INT )) with retval by lia.
      change (2 - 0) with 2.
      cancel (IntArray.full retval 2 (num2 :: num1 :: nil)).
    + lia.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      match goal with
      | Hprefix : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
          unfold pal_count_prefix in Hprefix;
          destruct Hprefix as [[Hk_lo Hk_hi] [Heven Hodd]]
      end.
      unfold problem_107_spec.
      replace (i - 1) with n0 in Heven by lia.
      replace (i - 1) with n0 in Hodd by lia.
      rewrite Heven, Hodd.
      reflexivity.
Qed.
