Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Import Coq.micromega.Lia.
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
From SimpleC.EE.CAV.verify_20260627_2119115577_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

(* ------------------------------------------------------------------ *)
(* Helper lemmas about digits / counting                              *)
(* ------------------------------------------------------------------ *)

Lemma Zrem_mod_nonneg : forall a b : Z, 0 <= a -> 0 < b -> Z.rem a b = a mod b.
Proof.
  intros. rewrite Z.rem_mod_nonneg; auto.
Qed.

Lemma Zquot_div_nonneg : forall a b : Z, 0 <= a -> 0 < b -> Z.quot a b = a / b.
Proof.
  intros. apply Zquot_Zdiv_pos; lia.
Qed.

Lemma Zquot_le_self : forall a b : Z, 0 <= a -> 0 < b -> a ÷ b <= a.
Proof.
  intros. apply Z.quot_le_upper_bound; auto.
  replace a with (1 * a) at 1 by lia.
  apply Z.mul_le_mono_nonneg_r; lia.
Qed.

Lemma c_digits_fuel_to_digits_fuel_eq :
  forall fuel p, 0 <= p ->
    c_digits_fuel fuel p = to_digits_fuel_nonzero fuel p.
Proof.
  induction fuel as [|fuel' IH]; intros p Hp.
  - reflexivity.
  - simpl. rewrite Z.abs_eq by lia.
    destruct (p =? 0) eqn:Hp0.
    + reflexivity.
    + f_equal.
      * apply Zrem_mod_nonneg; lia.
      * rewrite Zquot_div_nonneg by lia.
        apply IH. apply Z.div_pos; lia.
Qed.

Lemma to_digits_fuel_nonzero_abs :
  forall fuel n, to_digits_fuel_nonzero fuel n = to_digits_fuel_nonzero fuel (Z.abs n).
Proof.
  induction fuel as [|fuel' IH]; intros n.
  - reflexivity.
  - simpl. rewrite Z.abs_idemp. reflexivity.
Qed.

Lemma c_digits_to_digits_eq : forall n, c_digits n = to_digits n.
Proof.
  intros n. unfold c_digits, to_digits.
  destruct (Z.abs n =? 0) eqn:Hn.
  - reflexivity.
  - rewrite to_digits_fuel_nonzero_abs.
    rewrite c_digits_fuel_to_digits_fuel_eq by apply Z.abs_nonneg.
    reflexivity.
Qed.

Lemma c_digits_abs : forall n, c_digits (Z.abs n) = c_digits n.
Proof.
  intros n. unfold c_digits. rewrite Z.abs_idemp. reflexivity.
Qed.

Lemma count_result_c_abs : forall n, count_result_c (Z.abs n) = count_result_c n.
Proof.
  intros n. unfold count_result_c. rewrite c_digits_abs. reflexivity.
Qed.

Lemma Forall_c_digits_nonneg : forall n, Forall (fun d => 0 <= d) (c_digits n).
Proof.
  intros n. rewrite c_digits_to_digits_eq.
  unfold to_digits. destruct (Z.abs n =? 0) eqn:Hn.
  - constructor; [lia | constructor].
  - set (p := Z.abs n) in *.
    rewrite to_digits_fuel_nonzero_abs.
    assert (Hgen :
      forall fuel p, 0 <= p -> p < Z.of_nat fuel ->
        Forall (fun d => 0 <= d) (to_digits_fuel_nonzero fuel p)).
    { induction fuel as [|fuel' IH]; intros p0 Hp0 Hfuel0.
      - lia.
      - simpl. rewrite (Z.abs_eq p0 Hp0).
        destruct (p0 =? 0) eqn:Hp00.
        + constructor.
        + constructor.
          * apply Z.mod_pos_bound; lia.
          * apply IH.
            -- apply Z.div_pos; lia.
            -- assert (p0 / 10 < p0) by (apply Z.div_lt; lia). lia. }
    apply Hgen.
    + unfold p; apply Z.abs_nonneg.
    + unfold p; lia.
Qed.

Lemma Forall_to_digits_nonneg : forall n, Forall (fun d => 0 <= d) (to_digits n).
Proof.
  intros n. rewrite <- c_digits_to_digits_eq. apply Forall_c_digits_nonneg.
Qed.

Lemma digit_parity_even :
  forall d, 0 <= d -> Z.even d = negb (Z.eqb (Z.rem d 2) 1).
Proof.
  intros d Hd.
  destruct (Z.even d) eqn:Heven.
  - rewrite Zrem_mod_nonneg by lia.
    rewrite Zmod_even. rewrite Heven. reflexivity.
  - rewrite Zrem_mod_nonneg by lia.
    rewrite Zmod_even. rewrite Heven. reflexivity.
Qed.

Lemma count_digits_c_acc_eq :
  forall l e o (e0 o0 : nat),
    e = Z.of_nat e0 -> o = Z.of_nat o0 ->
    Forall (fun d => 0 <= d) l ->
    count_digits_c l e o =
    (Z.of_nat (fst (count_digits_acc l (e0, o0))),
     Z.of_nat (snd (count_digits_acc l (e0, o0)))).
Proof.
  induction l as [|d rest IH]; intros e o e0 o0 He Ho Hnonneg.
  - simpl. rewrite He, Ho. reflexivity.
  - simpl. inversion Hnonneg as [|? ? Hd Hrest].
    destruct (Z.eqb (Z.rem d 2) 1) eqn:Hodd.
    + apply Z.eqb_eq in Hodd.
      assert (Hos : o + 1 = Z.of_nat (S o0)) by (rewrite Ho; rewrite Nat2Z.inj_succ; lia).
      rewrite Hos.
      assert (HR :
        count_digits_c rest e (Z.of_nat (S o0)) =
        (Z.of_nat (fst (count_digits_acc rest (e0, S o0))),
         Z.of_nat (snd (count_digits_acc rest (e0, S o0))))).
      { apply IH; auto; lia. }
      rewrite HR.
      assert (Hde : Z.even d = false).
      { rewrite digit_parity_even by lia. rewrite Hodd. reflexivity. }
      rewrite Hde. reflexivity.
    + apply Z.eqb_neq in Hodd.
      assert (Hes : e + 1 = Z.of_nat (S e0)) by (rewrite He; rewrite Nat2Z.inj_succ; lia).
      rewrite Hes.
      assert (HR :
        count_digits_c rest (Z.of_nat (S e0)) o =
        (Z.of_nat (fst (count_digits_acc rest (S e0, o0))),
         Z.of_nat (snd (count_digits_acc rest (S e0, o0))))).
      { apply IH; auto; lia. }
      rewrite HR.
      assert (Hde : Z.even d = true).
      { rewrite digit_parity_even by lia. rewrite <- Z.eqb_neq in Hodd. rewrite Hodd. reflexivity. }
      rewrite Hde. reflexivity.
Qed.

Lemma count_result_c_impl_eq :
  forall num,
    count_result_c num =
    (Z.of_nat (fst (even_odd_count_impl num)),
     Z.of_nat (snd (even_odd_count_impl num))).
Proof.
  intros num. unfold count_result_c, even_odd_count_impl.
  rewrite c_digits_to_digits_eq.
  apply (count_digits_c_acc_eq _ _ _ 0%nat 0%nat); auto using Forall_to_digits_nonneg.
Qed.

Lemma digit_count_state_zero_count :
  forall num n2 n1,
    digit_count_state num 0 n2 n1 ->
    (n2, n1) = count_result_c num.
Proof.
  intros num n2 n1 H.
  unfold digit_count_state in H.
  destruct H as [_ [_ [_ [fuel [_ [Hcount _]]]]]].
  destruct fuel; simpl in Hcount; exact Hcount.
Qed.

Lemma problem_155_spec_of_count_result :
  forall num n2 n1,
    (n2, n1) = count_result_c num ->
    problem_155_spec num (n2 :: n1 :: nil).
Proof.
  intros num n2 n1 H.
  rewrite count_result_c_impl_eq in H.
  set (e := fst (even_odd_count_impl num)) in *.
  set (o := snd (even_odd_count_impl num)) in *.
  injection H as Heq1 Heq2.
  unfold problem_155_spec. exists e, o. split.
  - rewrite Heq1, Heq2. reflexivity.
  - unfold e, o. rewrite surjective_pairing. reflexivity.
Qed.

Lemma c_digits_fuel_length_bound :
  forall fuel w, 0 <= w -> w < Z.of_nat fuel ->
    Zlength (c_digits_fuel fuel w) <= Z.of_nat fuel.
Proof.
  induction fuel as [|fuel' IH]; intros w Hw Hfuel.
  - lia.
  - simpl. destruct (Z.abs w =? 0) eqn:Hw0.
    + rewrite Zlength_nil. lia.
    + assert (Habs : Z.abs w = w) by (apply Z.abs_eq; lia).
      rewrite Habs in *.
      set (h := w % 10) in *.
      set (t := c_digits_fuel fuel' (w ÷ 10)) in *.
      apply Z.le_trans with (Zlength t + 1).
      * assert (EQ : Zlength (h :: t) = Zlength t + 1).
        { rewrite Zlength_cons. unfold Z.succ. lia. }
        apply Z.eq_le_incl. exact EQ.
      * apply Z.le_trans with (Z.of_nat fuel' + 1).
        -- assert (Hq : 0 <= w ÷ 10) by (apply Z.quot_pos; lia).
           assert (Hwdiv : w ÷ 10 < w) by (apply Z.quot_lt; lia).
           assert (Hwle : w <= Z.of_nat fuel') by lia.
           assert (HZ : Zlength t <= Z.of_nat fuel').
           { refine (IH (w ÷ 10) _ _); lia. }
           lia.
        -- assert (HS : Z.of_nat (S fuel') = Z.of_nat fuel' + 1) by (apply Nat2Z.inj_succ).
           apply Z.eq_le_incl. symmetry. apply HS.
Qed.

(* ------------------------------------------------------------------ *)
(* Witness proofs                                                     *)
(* ------------------------------------------------------------------ *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
  all: try entailer!.
  all: try (unfold Zabs; rewrite Z.abs_eq; auto).
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
  all: try entailer!.
  all: try (unfold Zabs; rewrite Z.abs_neq; auto).
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists (cons n2 (cons n1 nil)) 2 retval_2.
  all: try entailer!.
  sep_apply_l_atomic (IntArray.seg_single retval_2 0 n2).
  sep_apply_l_atomic (IntArray.seg_single retval_2 1 n1).
  simpl.
  sep_apply_l_atomic (derivable1_sepcon_comm (IntArray.seg retval_2 1 2 (n1 :: nil)) (IntArray.seg retval_2 0 1 (n2 :: nil))).
  sep_apply_l_atomic (IntArray.seg_merge_to_full retval_2 0 1 2 (cons n2 nil) (cons n1 nil)).
  all: try entailer!.
  replace (retval_2 + 0 * sizeof ( INT )) with retval_2 by lia.
  replace (2 - 0) with 2 by lia.
  simpl.
  cancel (IntArray.full retval_2 2 (n2 :: n1 :: nil)).
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  entailer!.
  unfold digit_count_state, count_result_c.
  repeat split; try lia.
  exists (Z.to_nat retval + 1)%nat.
  split; [lia|].
  split.
  - unfold Zabs in H0. rewrite H0.
    assert (Hnz : Z.abs num_pre =? 0 = false)
      by (rewrite Z.eqb_neq; unfold Zabs in H0; lia).
    unfold c_digits. rewrite Hnz. reflexivity.
  - apply Z.le_trans with (Z.of_nat (Z.to_nat retval + 1)).
    + apply c_digits_fuel_length_bound; unfold Zabs in *; lia.
    + unfold Zabs in H0. lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  entailer!.
  unfold digit_count_state, count_result_c, c_digits.
  repeat split; try lia.
  unfold Zabs in H0. assert (num_pre = 0) by lia. subst.
  exists 1%nat.
  split; [lia|].
  split.
  - simpl; try rewrite Z.eqb_refl; simpl; reflexivity.
  - simpl. lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  - pose proof (Zrem_lt_pos_pos w 10); lia.
  - pose proof (Zrem_lt_pos_pos w 10); lia.
  - apply Z.quot_pos; lia.
  - unfold digit_count_state in H1.
    destruct H1 as [Hwpos [He [Ho [fuel [Hcond [Hcount Hlen]]]]]].
    unfold digit_count_state.
    split; [apply Z.quot_pos; lia |].
    split; [lia |].
    split; [lia |].
    destruct fuel as [|fuel'].
    + assert (Z.of_nat 0 = 0) by reflexivity. lia.
    + exists fuel'.
      assert (Hpos : w > 0) by lia.
      assert (Hwabs : Z.abs w = w) by (apply Z.abs_eq; lia).
      assert (Hwnz : Z.abs w =? 0 = false) by (rewrite Z.eqb_neq; rewrite Hwabs; lia).
      split.
      * right.
        destruct Hcond as [Hcond | Hcond]; [lia |].
        assert (Hwlt : 0 < w) by lia.
        pose proof (Z.quot_lt w 10 Hwlt ltac:(lia)) as Hquot.
        lia.
      * split.
        -- simpl in Hcount.
           rewrite Hwnz in Hcount. simpl in Hcount.
           rewrite Hwabs in Hcount.
           assert (Hodd : Z.rem (w % 10) 2 = 1) by assumption.
           rewrite Hodd in Hcount. simpl in Hcount. rewrite Hcount. reflexivity.
        -- simpl in Hlen.
           rewrite Hwnz in Hlen. simpl in Hlen.
           rewrite Hwabs in Hlen.
           assert (EQ : Zlength (w % 10 :: c_digits_fuel fuel' (w ÷ 10)) = Zlength (c_digits_fuel fuel' (w ÷ 10)) + 1).
           { rewrite Zlength_cons. unfold Z.succ. lia. }
           lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  - pose proof (Zrem_lt_pos_pos w 10); lia.
  - pose proof (Zrem_lt_pos_pos w 10); lia.
  - apply Z.quot_pos; lia.
  - unfold digit_count_state in H1.
    destruct H1 as [Hwpos [He [Ho [fuel [Hcond [Hcount Hlen]]]]]].
    unfold digit_count_state.
    split; [apply Z.quot_pos; lia |].
    split; [lia |].
    split; [lia |].
    destruct fuel as [|fuel'].
    + assert (Z.of_nat 0 = 0) by reflexivity. lia.
    + exists fuel'.
      assert (Hpos : w > 0) by lia.
      assert (Hwabs : Z.abs w = w) by (apply Z.abs_eq; lia).
      assert (Hwnz : Z.abs w =? 0 = false) by (rewrite Z.eqb_neq; rewrite Hwabs; lia).
      split.
      * right.
        destruct Hcond as [Hcond | Hcond]; [lia |].
        assert (Hwlt : 0 < w) by lia.
        pose proof (Z.quot_lt w 10 Hwlt ltac:(lia)) as Hquot.
        lia.
      * split.
        -- simpl in Hcount.
           rewrite Hwnz in Hcount. simpl in Hcount.
           rewrite Hwabs in Hcount.
           assert (Heven : Z.eqb (Z.rem (w % 10) 2) 1 = false).
           { rewrite Z.eqb_neq. assumption. }
           rewrite Heven in Hcount. simpl in Hcount. rewrite Hcount. reflexivity.
        -- simpl in Hlen.
           rewrite Hwnz in Hlen. simpl in Hlen.
           rewrite Hwabs in Hlen.
           assert (EQ : Zlength (w % 10 :: c_digits_fuel fuel' (w ÷ 10)) = Zlength (c_digits_fuel fuel' (w ÷ 10)) + 1).
           { rewrite Zlength_cons. unfold Z.succ. lia. }
           lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_3 : p155_even_odd_count_entail_wit_3.
Proof.
  pre_process.
  Exists num_pre.
  entailer!.
  assert (Hw0 : w = 0) by lia.
  apply problem_155_spec_of_count_result.
  rewrite Hw0 in H.
  apply digit_count_state_zero_count.
  exact H.
Qed.
