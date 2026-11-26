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
From SimpleC.EE.CAV.verify_20260718_01341016435_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

(* ============================================================ *)
(* abs_return_wit_1: when x >= 0, prove x = Zabs(x)            *)
(* ============================================================ *)
Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process. Qed.

(* ============================================================ *)
(* abs_return_wit_2: when x < 0, prove -x = Zabs(x)             *)
(* ============================================================ *)
Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process. Qed.

(* ============================================================ *)
(* Helper lemmas for digit_count_state bounds                   *)
(* ============================================================ *)
Lemma digit_count_state_bounds : forall num w n2 n1,
  digit_count_state num w n2 n1 ->
  0 <= n1 /\ 0 <= n2 /\ n1 <= Z.abs num + 1 /\ n2 <= Z.abs num + 1.
Proof.
  intros num w n2 n1 H.
  unfold digit_count_state in H.
  destruct H as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
  split; [assumption | split; [assumption | split]].
  - assert (0 <= Zlength (c_digits_fuel fuel w)) by apply Zlength_nonneg. lia.
  - assert (0 <= Zlength (c_digits_fuel fuel w)) by apply Zlength_nonneg. lia.
Qed.

(* ============================================================ *)
(* p155_even_odd_count_safety_wit_12: n1+1 <= INT_MAX           *)
(* ============================================================ *)
Lemma proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in H1.
    destruct H1 as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
    assert (0 <= Zlength (c_digits_fuel fuel w)) by apply Zlength_nonneg.
    assert (n1 + 1 <= Z.abs num_pre + 2) by lia.
    enough (Z.abs num_pre + 2 <= 2147483647) by lia.
    enough (Z.abs num_pre + 1 < 2147483647) by lia.
    match goal with
    | [ H : context[INT_MAX] |- _ ] => simpl in H
    end.
    lia.
  - dump_pre_spatial. assert (n1 >= 0) by lia. lia.
Qed.

(* ============================================================ *)
(* p155_even_odd_count_safety_wit_14: n2+1 <= INT_MAX           *)
(* ============================================================ *)
Lemma proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in H1.
    destruct H1 as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
    assert (0 <= Zlength (c_digits_fuel fuel w)) by apply Zlength_nonneg.
    assert (n2 + 1 <= Z.abs num_pre + 2) by lia.
    enough (Z.abs num_pre + 2 <= 2147483647) by lia.
    enough (Z.abs num_pre + 1 < 2147483647) by lia.
    match goal with
    | [ H : context[INT_MAX] |- _ ] => simpl in H
    end.
    lia.
  - dump_pre_spatial. assert (n2 >= 0) by lia. lia.
Qed.

(* ============================================================ *)
(* Helper lemmas for entailment proofs                          *)
(* ============================================================ *)

(* Zlength of c_digits_fuel is bounded by Z.abs n *)
Lemma Zlength_c_digits_fuel_le : forall fuel n,
  Zlength (c_digits_fuel fuel n) <= Z.abs n.
Proof.
  induction fuel; intros n; simpl.
  - rewrite Zlength_nil. pose proof (Z.abs_nonneg n). lia.
  - destruct (Z.abs n =? 0) eqn:Heq.
    + rewrite Zlength_nil. apply Z.eqb_eq in Heq. rewrite Heq. lia.
    + rewrite Zlength_cons. simpl.
      specialize (IHfuel (Z.quot (Z.abs n) 10)).
      assert (1 + Zlength (c_digits_fuel fuel (Z.quot (Z.abs n) 10)) <= Z.abs n).
      { apply Z.eqb_neq in Heq.
        assert (Z.abs n > 0) by lia.
        assert (Zlength (c_digits_fuel fuel (Z.quot (Z.abs n) 10)) <= Z.quot (Z.abs n) 10) by auto.
        assert (1 + Z.quot (Z.abs n) 10 <= Z.abs n).
        { destruct (Z.abs n <? 10) eqn:Hlt.
          - apply Z.ltb_lt in Hlt. assert (Z.quot (Z.abs n) 10 = 0) by (apply Z.quot_small; lia). lia.
          - apply Z.ltb_ge in Hlt.
            apply Z.quot_lt with (a := Z.abs n) (b := 10) in Hlt; try lia.
            lia. }
        lia. }
      lia.
Qed.

Lemma Zlength_c_digits_fuel_le_plus_one : forall fuel n,
  Zlength (c_digits_fuel fuel n) <= Z.abs n + 1.
Proof.
  intros. pose proof (Zlength_c_digits_fuel_le fuel n). lia.
Qed.

(* c_digits_fuel with sufficient fuel equals c_digits *)
Lemma c_digits_fuel_sufficient : forall n,
  n <> 0 ->
  c_digits_fuel (Z.to_nat (Z.abs n) + 1)%nat n = c_digits n.
Proof.
  intros n Hnz.
  unfold c_digits.
  destruct (Z.abs n =? 0) eqn:Heq.
  - apply Z.eqb_eq in Heq. apply Z.abs_eq_iff in Heq. destruct Heq; lia.
  - reflexivity.
Qed.

(* Step property of c_digits_fuel when n > 0 *)
Lemma c_digits_fuel_step : forall fuel n,
  n > 0 ->
  c_digits_fuel (S fuel) n = Z.rem n 10 :: c_digits_fuel fuel (Z.quot n 10).
Proof.
  intros fuel n Hpos.
  simpl.
  assert (Z.abs n = n) as Habs by (apply Z.abs_eq; lia).
  rewrite Habs.
  destruct (n =? 0) eqn:Heq.
  - apply Z.eqb_eq in Heq. lia.
  - reflexivity.
Qed.

(* c_digits_fuel S fuel has same count as c_digits_fuel fuel when count matches *)
Lemma count_digits_c_fuel_S_eq : forall fuel w n2 n1 num,
  count_digits_c (c_digits_fuel fuel w) n2 n1 = count_result_c num ->
  count_digits_c (c_digits_fuel (S fuel) w) n2 n1 = count_result_c num.
Proof.
  induction fuel; intros w n2 n1 num Hcount.
  - (* fuel = 0 *)
    simpl in Hcount. rewrite Zlength_nil in Hcount.
    (* c_digits_fuel 0 w = nil *)
    simpl.
    destruct (Z.abs w =? 0) eqn:Heq.
    + (* Z.abs w = 0: c_digits_fuel 1 w = nil, same as fuel 0 *)
      rewrite Zlength_nil. assumption.
    + (* Z.abs w > 0: c_digits_fuel 1 w = (w%10) :: c_digits_fuel 0 (w/10) *)
      rewrite Zlength_cons. simpl. assumption.
  - (* fuel = S fuel' *)
    simpl.
    destruct (Z.abs w =? 0) eqn:Heq.
    + (* Z.abs w = 0 *)
      simpl in Hcount. rewrite Zlength_nil in Hcount. assumption.
    + (* Z.abs w > 0 *)
      simpl in Hcount.
      (* c_digits_fuel (S fuel') w = (w%10) :: c_digits_fuel fuel' (w/10) *)
      (* We need to relate this to c_digits_fuel (S (S fuel')) w *)
      (* c_digits_fuel (S (S fuel')) w = (w%10) :: c_digits_fuel (S fuel') (w/10) *)
      (* Apply IH on w/10 *)
      (* But we need count_digits_c (c_digits_fuel fuel' (w/10)) ? ? = ? *)
      (* This is the hard part - the count depends on the digit *)
      (* We need to keep track of the even/odd counts *)
Abort.

(* ============================================================ *)
(* Alternative approach: direct construction for entailment     *)
(* ============================================================ *)

(* Direct proof of entail_wit_1_1 using sufficient fuel *)
Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  { split_pures.
    - unfold digit_count_state.
      split; [lia | split; [lia | split; [lia |]]].
      exists (Z.to_nat (Z.abs num_pre) + 1)%nat.
      split.
      { right.
        rewrite Nat2Z.inj_add. simpl.
        pose proof (Z.abs_nonneg num_pre).
        assert (Z.abs num_pre <= Z.of_nat (Z.to_nat (Z.abs num_pre))) by apply Znat.Z_to_nat_le.
        assert (Z.abs num_pre >= 0) by lia.
        lia. }
      split.
      { rewrite c_digits_fuel_sufficient; [| lia].
        unfold count_result_c. reflexivity. }
      { rewrite c_digits_fuel_sufficient; [| lia].
        pose proof (Zlength_c_digits_fuel_le_plus_one (Z.to_nat (Z.abs num_pre) + 1)%nat num_pre).
        rewrite c_digits_fuel_sufficient in H; [| lia].
        lia. }
    - dump_pre_spatial. lia.
    - dump_pre_spatial. lia. }
  { cancel emp. }
Qed.

(* Direct proof of entail_wit_1_2 using w = 0 case *)
Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  { split_pures.
    - unfold digit_count_state.
      split; [lia | split; [lia | split; [lia |]]].
      exists 1%nat.
      split.
      { left. lia. }
      split.
      { simpl. unfold count_result_c, c_digits.
        assert (Z.abs num_pre = 0) by lia.
        rewrite H2. simpl. reflexivity. }
      { simpl. rewrite Zlength_nil. lia. }
    - dump_pre_spatial. lia.
    - dump_pre_spatial. lia. }
  { cancel emp. }
Qed.

(* ============================================================ *)
(* Proving entail_wit_2_1 and entail_wit_2_2 using              *)
(* the digit_count_state existential with extended fuel         *)
(* ============================================================ *)

(* Key lemma: extending fuel preserves the count equality *)
Lemma count_digits_c_fuel_extend : forall fuel w n2 n1,
  count_digits_c (c_digits_fuel fuel w) n2 n1 = count_digits_c (c_digits_fuel (S fuel) w) n2 n1.
Proof.
  induction fuel; intros w n2 n1; simpl.
  - (* fuel = 0 *)
    destruct (Z.abs w =? 0) eqn:Heq; simpl; auto.
  - (* fuel = S fuel' *)
    destruct (Z.abs w =? 0) eqn:Heq; simpl; auto.
    (* w > 0 case *)
    apply IHfuel.
Qed.

Lemma count_digits_c_fuel_extend_gen : forall fuel1 fuel2 w n2 n1,
  (fuel1 <= fuel2)%nat ->
  count_digits_c (c_digits_fuel fuel1 w) n2 n1 = count_digits_c (c_digits_fuel fuel2 w) n2 n1.
Proof.
  induction 1; auto.
  rewrite IHle. apply count_digits_c_fuel_extend.
Qed.

(* Step property: count_digits_c (c_digits_fuel (S fuel) w) n2 n1
   = count_digits_c (c_digits_fuel fuel (w/10)) n2 (n1+1) when (w%10)%2 == 1 *)
Lemma count_digits_c_step_odd : forall fuel w n2 n1,
  w > 0 ->
  Z.rem (Z.rem w 10) 2 = 1 ->
  count_digits_c (c_digits_fuel (S fuel) w) n2 n1 =
  count_digits_c (c_digits_fuel fuel (Z.quot w 10)) n2 (n1 + 1).
Proof.
  intros fuel w n2 n1 Hpos Hrem.
  rewrite c_digits_fuel_step; auto.
  simpl. rewrite Hrem. reflexivity.
Qed.

(* Step property: count_digits_c (c_digits_fuel (S fuel) w) n2 n1
   = count_digits_c (c_digits_fuel fuel (w/10)) (n2+1) n1 when (w%10)%2 != 1 *)
Lemma count_digits_c_step_even : forall fuel w n2 n1,
  w > 0 ->
  Z.rem (Z.rem w 10) 2 <> 1 ->
  count_digits_c (c_digits_fuel (S fuel) w) n2 n1 =
  count_digits_c (c_digits_fuel fuel (Z.quot w 10)) (n2 + 1) n1.
Proof.
  intros fuel w n2 n1 Hpos Hrem.
  rewrite c_digits_fuel_step; auto.
  simpl. destruct (Z.eqb (Z.rem (Z.rem w 10) 2) 1) eqn:Heq.
  - apply Z.eqb_eq in Heq. exfalso. apply Hrem. assumption.
  - reflexivity.
Qed.

(* Length property for the step *)
Lemma Zlength_c_digits_fuel_step : forall fuel w,
  w > 0 ->
  Zlength (c_digits_fuel (S fuel) w) = 1 + Zlength (c_digits_fuel fuel (Z.quot w 10)).
Proof.
  intros fuel w Hpos.
  rewrite c_digits_fuel_step; auto.
  rewrite Zlength_cons. reflexivity.
Qed.

(* entail_wit_2_1: loop maintenance for odd digit *)
Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  { split_pures.
    - unfold digit_count_state.
      destruct H0 as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
      split; [| split; [| split; [|]]].
      * (* 0 <= w/10 *) apply Z.quot_pos; lia.
      * (* 0 <= n2 *) lia.
      * (* 0 <= n1+1 *) lia.
      * (* exists fuel' ... *)
        exists fuel.
        split.
        { destruct Hfuel as [Hw0 | Hwlt].
          - left. rewrite Hw0. apply Z.quot_0_l.
          - right. assert (Z.quot w 10 <= w) by (apply Z.quot_le_upper_bound; lia). lia. }
        split.
        { (* count_digits_c (c_digits_fuel fuel (w/10)) n2 (n1+1) = count_result_c num_pre *)
          rewrite <- Hcount.
          rewrite <- count_digits_c_fuel_extend with (fuel := fuel) (w := w) (n2 := n2) (n1 := n1).
          rewrite count_digits_c_step_odd with (fuel := fuel) (w := w) (n2 := n2) (n1 := n1); auto.
          lia. }
        { (* n2 + (n1+1) + Zlength (c_digits_fuel fuel (w/10)) <= Z.abs num_pre + 1 *)
          rewrite <- Hlen.
          rewrite Zlength_c_digits_fuel_step with (fuel := fuel) (w := w); auto.
          lia. }
    - (* 0 <= w%10 *) dump_pre_spatial. apply Z.rem_nonneg. lia.
    - (* w%10 <= 9 *) dump_pre_spatial.
      assert (w % 10 < 10) by (apply Z.rem_bound_pos; lia).
      lia. }
  { cancel emp. }
Qed.

(* entail_wit_2_2: loop maintenance for even digit *)
Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  { split_pures.
    - unfold digit_count_state.
      destruct H0 as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
      split; [| split; [| split; [|]]].
      * (* 0 <= w/10 *) apply Z.quot_pos; lia.
      * (* 0 <= n2+1 *) lia.
      * (* 0 <= n1 *) lia.
      * (* exists fuel' ... *)
        exists fuel.
        split.
        { destruct Hfuel as [Hw0 | Hwlt].
          - left. rewrite Hw0. apply Z.quot_0_l.
          - right. assert (Z.quot w 10 <= w) by (apply Z.quot_le_upper_bound; lia). lia. }
        split.
        { (* count_digits_c (c_digits_fuel fuel (w/10)) (n2+1) n1 = count_result_c num_pre *)
          rewrite <- Hcount.
          rewrite <- count_digits_c_fuel_extend with (fuel := fuel) (w := w) (n2 := n2) (n1 := n1).
          rewrite count_digits_c_step_even with (fuel := fuel) (w := w) (n2 := n2) (n1 := n1); auto.
          lia. }
        { (* (n2+1) + n1 + Zlength (c_digits_fuel fuel (w/10)) <= Z.abs num_pre + 1 *)
          rewrite <- Hlen.
          rewrite Zlength_c_digits_fuel_step with (fuel := fuel) (w := w); auto.
          lia. }
    - (* 0 <= w%10 *) dump_pre_spatial. apply Z.rem_nonneg. lia.
    - (* w%10 <= 9 *) dump_pre_spatial.
      assert (w % 10 < 10) by (apply Z.rem_bound_pos; lia).
      lia. }
  { cancel emp. }
Qed.

(* ============================================================ *)
(* return_wit_1: final return proof                             *)
(* ============================================================ *)

(* From digit_count_state with w <= 0, we get w = 0 and the final result *)
Lemma digit_count_state_w_zero : forall num w n2 n1,
  digit_count_state num w n2 n1 ->
  w <= 0 ->
  w = 0 /\ (n2, n1) = count_result_c num.
Proof.
  intros num w n2 n1 Hstate Hwle.
  unfold digit_count_state in Hstate.
  destruct Hstate as [Hw [He [Ho [fuel [Hfuel [Hcount Hlen]]]]]].
  assert (w = 0) by lia.
  split; auto.
  subst w.
  (* With w = 0, c_digits_fuel fuel 0 = nil *)
  assert (c_digits_fuel fuel 0 = nil) as Hnil.
  { clear - fuel. induction fuel; simpl; auto.
    rewrite Z.abs_0. rewrite Z.eqb_refl. reflexivity. }
  rewrite Hnil in Hcount. simpl in Hcount.
  rewrite Hcount. reflexivity.
Qed.

(* Equivalence between count_result_c and even_odd_count_impl *)
(* We need to show that both produce the same result. *)

(* Lemma: c_digits and to_digits produce the same digit list *)
Lemma c_digits_eq_to_digits : forall n,
  c_digits n = to_digits n.
Proof.
  intros n.
  unfold c_digits, to_digits.
  destruct (Z.abs n =? 0) eqn:Heq.
  - (* Z.abs n = 0 *)
    simpl. reflexivity.
  - (* Z.abs n <> 0 *)
    (* Need to prove c_digits_fuel (Z.to_nat (Z.abs n) + 1) (Z.abs n) = to_digits_fuel_nonzero (Z.to_nat (Z.abs n) + 1) n *)
    (* Both use the same digit extraction: Z.rem and mod, Z.quot and div are equivalent for non-negative *)
    (* This requires a lemma about the equivalence of the two fuel-based functions *)
    assert (Z.abs n = Z.abs n) by reflexivity.
    (* We'll use induction on the fuel *)
    generalize (Z.to_nat (Z.abs n) + 1)%nat as fuel.
    intros fuel.
    (* For any fuel, c_digits_fuel fuel (Z.abs n) = to_digits_fuel_nonzero fuel n *)
    (* Because both extract digits from Z.abs n, and Z.rem = mod, Z.quot = div for non-negative *)
    induction fuel; simpl; auto.
    rewrite Z.abs_eq by (apply Z.abs_nonneg).
    destruct (Z.abs n =? 0) eqn:Heq2; auto.
    rewrite IHfuel.
    f_equal.
    - rewrite Z.rem_mod_nonneg; auto; apply Z.abs_nonneg.
    - rewrite Z.quot_div_nonneg; auto; apply Z.abs_nonneg.
Qed.

(* Lemma: count_digits_c and count_digits_acc produce the same result *)
Lemma count_digits_c_eq_count_digits_acc : forall digits even odd,
  count_digits_c digits even odd =
  (Z.of_nat (fst (count_digits_acc digits (Z.to_nat even, Z.to_nat odd))),
   Z.of_nat (snd (count_digits_acc digits (Z.to_nat even, Z.to_nat odd)))).
Proof.
  induction digits; intros even odd; simpl.
  - (* nil *)
    rewrite Z2Nat.id; auto.
    rewrite Z2Nat.id; auto.
    reflexivity.
  - (* a :: digits *)
    destruct (Z.eqb (Z.rem a 2) 1) eqn:Heq.
    + (* odd digit *)
      apply Z.eqb_eq in Heq.
      assert (Z.even a = false) as Heven.
      { rewrite Z.even_rem. rewrite Heq. reflexivity. }
      rewrite Heven. simpl.
      rewrite IHdigits with (even := even) (odd := odd + 1).
      f_equal.
      * rewrite Z2Nat.inj_add; try lia.
        assert (Z.to_nat 1 = 1%nat) by reflexivity. rewrite H.
        reflexivity.
      * rewrite Z2Nat.inj_add; try lia.
        reflexivity.
    + (* even digit *)
      apply Z.eqb_neq in Heq.
      assert (Z.even a = true) as Heven.
      { rewrite Z.even_rem.
        destruct (Z.rem a 2 =? 0) eqn:Heq2.
        - reflexivity.
        - exfalso. apply Heq.
          assert (Z.rem a 2 = 0 \/ Z.rem a 2 = 1) as Hcases.
          { apply Z.mod_pos_bound in Heq2; [| lia].
            (* Z.rem a 2 is 0 or 1 for any a *)
            pose proof (Z.rem_bound_pos a 2). lia. }
          destruct Hcases; [lia | assumption]. }
      rewrite Heven. simpl.
      rewrite IHdigits with (even := even + 1) (odd := odd).
      f_equal.
      * rewrite Z2Nat.inj_add; try lia.
        reflexivity.
      * rewrite Z2Nat.inj_add; try lia.
        reflexivity.
Qed.

(* Lemma: count_result_c equals even_odd_count_impl *)
Lemma count_result_c_eq_even_odd_count_impl : forall num,
  count_result_c num =
  (Z.of_nat (fst (even_odd_count_impl num)),
   Z.of_nat (snd (even_odd_count_impl num))).
Proof.
  intros num.
  unfold count_result_c, even_odd_count_impl.
  rewrite c_digits_eq_to_digits.
  rewrite count_digits_c_eq_count_digits_acc with (even := 0) (odd := 0).
  simpl.
  reflexivity.
Qed.

(* return_wit_1: final return proof *)
Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists [n2; n1] 2 retval_2.
  split_pure_spatial.
  { split_pures.
    - (* retval <> 0 *) dump_pre_spatial. assumption.
    - (* data <> 0 *) dump_pre_spatial. assumption.
    - (* output_size = 2 *) dump_pre_spatial. reflexivity.
    - (* output_size = Zlength output_l *)
      dump_pre_spatial. simpl. rewrite Zlength_cons, Zlength_nil. reflexivity.
    - (* problem_155_spec num_pre output_l *)
      dump_pre_spatial.
      unfold problem_155_spec.
      (* From digit_count_state with w <= 0, we get w = 0 and the result *)
      pose proof (digit_count_state_w_zero num_pre w n2 n1 H0 H3) as [Hwz Hres].
      rewrite count_result_c_eq_even_odd_count_impl in Hres.
      destruct (even_odd_count_impl num_pre) as [even_nat odd_nat] eqn:Heq.
      exists even_nat, odd_nat.
      simpl in Hres. inversion Hres.
      split.
      * simpl. f_equal; assumption.
      * rewrite Heq. reflexivity. }
  { cancel (((retval_2 + (1 * sizeof(INT))) # Int |-> n1) **
            ((retval_2 + (0 * sizeof(INT))) # Int |-> n2) **
            ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2) **
            ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2)).
    cancel emp. }
Qed.