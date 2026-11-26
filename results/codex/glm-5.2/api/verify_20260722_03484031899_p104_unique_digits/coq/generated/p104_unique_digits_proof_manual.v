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
From SimpleC.EE.CAV.verify_20260722_03484031899_p104_unique_digits Require Import p104_unique_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p104_unique_digits.
Local Open Scope sac.

(* === HELPER LEMMAS === *)

Lemma nat_to_digits_fueled_irrel : forall (m fuel1 fuel2 : nat), (fuel1 >= m)%nat -> (fuel2 >= m)%nat ->
  nat_to_digits_fueled m fuel1 = nat_to_digits_fueled m fuel2.
Proof.
  intros m fuel1. revert m. induction fuel1 as [|f1' IH]; intros m fuel2 Hf1 Hf2.
  - assert (m = 0%nat) by lia. subst. destruct fuel2; simpl; reflexivity.
  - destruct m as [|m'].
    + destruct fuel2; simpl; reflexivity.
    + destruct fuel2 as [|f2'].
      * lia.
      * assert (Hstep1 : nat_to_digits_fueled (S m') (S f1') 
          = Nat.modulo (S m') 10 :: nat_to_digits_fueled (Nat.div (S m') 10) f1') by reflexivity.
        assert (Hstep2 : nat_to_digits_fueled (S m') (S f2') 
          = Nat.modulo (S m') 10 :: nat_to_digits_fueled (Nat.div (S m') 10) f2') by reflexivity.
        rewrite Hstep1, Hstep2. f_equal.
        assert (Hsm10 : (Nat.div (S m') 10 <= m')%nat).
        { pose proof (Nat.div_mod_eq (S m') 10) as Hdm.
          pose proof (Nat.mod_upper_bound (S m') 10 ltac:(lia)) as Hr.
          lia. }
        apply IH; lia.
Qed.

Lemma nat_to_digits_cons : forall n, (0 < n)%nat ->
  nat_to_digits n = Nat.modulo n 10 :: nat_to_digits (Nat.div n 10).
Proof.
  intros n Hn. unfold nat_to_digits.
  assert (Hstep : nat_to_digits_fueled n n 
    = Nat.modulo n 10 :: nat_to_digits_fueled (Nat.div n 10) (Nat.pred n)).
  { destruct n. lia. reflexivity. }
  rewrite Hstep.
  assert (Hpred : (Nat.pred n >= Nat.div n 10)%nat).
  { destruct n. lia. assert (Hsm10 : (Nat.div (S n) 10 <= n)%nat).
    { pose proof (Nat.div_mod_eq (S n) 10) as Hdm.
      pose proof (Nat.mod_upper_bound (S n) 10 ltac:(lia)) as Hr.
      lia. }
    lia. }
  rewrite (nat_to_digits_fueled_irrel (Nat.div n 10) (Nat.pred n) (Nat.div n 10) Hpred (Nat.le_refl _)).
  reflexivity.
Qed.

Lemma hoo_bool_cons : forall n, (0 < n)%nat ->
  has_only_odd_digits_bool n = andb (odd_digit_bool_104 (Nat.modulo n 10)) (has_only_odd_digits_bool (Nat.div n 10)).
Proof.
  intros n Hn. unfold has_only_odd_digits_bool.
  rewrite nat_to_digits_cons by exact Hn. simpl. reflexivity.
Qed.

Lemma only_odd_digits_zero : only_odd_digits 0.
Proof. unfold only_odd_digits, has_only_odd_digits_bool, nat_to_digits. reflexivity. Qed.

Lemma bool_complement : forall (b : bool), b = false <-> b <> true.
Proof. destruct b; split; intro H; try discriminate; try reflexivity; try (exfalso; apply H; reflexivity). Qed.

Lemma odd_digit_bool_104_true : forall d, (d <= 9)%nat ->
  odd_digit_bool_104 d = true <-> (Nat.modulo d 2 <> 0)%nat.
Proof.
  intros d Hd. unfold odd_digit_bool_104.
  destruct d as [|[|[|[|[|[|[|[|[|[|d']]]]]]]]]] ;
  simpl ; split ; intros ; try reflexivity ; try discriminate ; try lia.
Qed.

Lemma Z2nat_div10 : forall n, 0 <= n -> Z.to_nat (n / 10) = (Z.to_nat n / 10)%nat.
Proof. intros n Hn. apply Z2Nat.inj_div; auto. lia. Qed.

Lemma Z2nat_mod10 : forall n, 0 <= n -> Z.to_nat (n mod 10) = (Z.to_nat n mod 10)%nat.
Proof. intros n Hn. apply Z2Nat.inj_mod; auto. lia. Qed.

Lemma Z2nat_mod2 : forall n, 0 <= n -> Z.to_nat (n mod 2) = (Z.to_nat n mod 2)%nat.
Proof. intros n Hn. apply Z2Nat.inj_mod; auto. lia. Qed.

Lemma Zmod2_eq : forall n, 0 <= n -> n mod 2 = (n mod 10) mod 2.
Proof.
  intros n Hn.
  assert (Hneq10 : (10 <> 0)%Z) by lia.
  assert (Hneq2 : (2 <> 0)%Z) by lia.
  pose proof (Z.div_mod n 10 Hneq10) as Hd.
  rewrite Hd at 1.
  replace (10 * (n / 10) + n mod 10) with (n mod 10 + (5 * (n / 10)) * 2) by lia.
  exact (Z.mod_add (n mod 10) (5 * (n / 10)) 2 Hneq2).
Qed.

Lemma mod2_nat_Z : forall num, 0 <= num -> 
  Nat.modulo (Z.to_nat num mod 10) 2 = Z.to_nat (num mod 2).
Proof.
  intros num Hpos.
  assert (Hb10 : 0 <= num mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  rewrite <- Z2nat_mod10 by exact Hpos.
  rewrite <- Z2nat_mod2 by lia.
  rewrite (Zmod2_eq num Hpos).
  reflexivity.
Qed.

Lemma Z2nat_eq0 : forall n, 0 <= n -> (Z.to_nat n = 0%nat <-> n = 0%Z).
Proof.
  intros n Hn. split; intros H.
  - pose proof (Z2Nat.id n Hn) as Hid. rewrite H in Hid. simpl in Hid. lia.
  - rewrite H. reflexivity.
Qed.

Lemma Z2nat_neq0 : forall n, 0 <= n -> (Z.to_nat n <> 0%nat <-> n <> 0%Z).
Proof.
  intros n Hn. pose proof (Z2nat_eq0 n Hn) as Heq. 
  split; intros H HC.
  - apply H. apply (proj2 Heq). exact HC.
  - apply H. apply (proj1 Heq). exact HC.
Qed.

Lemma Z2nat_pos : forall n, 0 < n -> (0 < Z.to_nat n)%nat.
Proof.
  intros n Hn. pose proof (Z2Nat.id n (Z.lt_le_incl 0 n Hn)) as Hid.
  destruct (Z.to_nat n) eqn:E.
  - simpl in Hid. lia.
  - lia.
Qed.

Lemma odd_digit_helper : forall num, 0 < num ->
  odd_digit_bool_104 (Nat.modulo (Z.to_nat num) 10)%nat = true <-> num mod 2 <> 0.
Proof.
  intros num Hpos.
  assert (Hb2 : 0 <= num mod 2 < 2) by (apply Z.mod_pos_bound; lia).
  assert (Hd : (Nat.modulo (Z.to_nat num) 10 <= 9)%nat).
  { pose proof (Nat.mod_upper_bound (Z.to_nat num) 10 ltac:(lia)). lia. }
  apply odd_digit_bool_104_true in Hd.
  rewrite Hd.
  rewrite (mod2_nat_Z num (Z.lt_le_incl 0 num Hpos)).
  apply Z2nat_neq0. lia.
Qed.

Lemma even_digit_has_even : forall num, 0 < num -> num mod 2 = 0 -> has_even_digit num.
Proof.
  intros num Hpos Hmod. unfold has_even_digit. rewrite bool_complement.
  rewrite hoo_bool_cons; [|apply Z2nat_pos; exact Hpos].
  rewrite <- Z2nat_div10 by lia.
  assert (Heven_digit : odd_digit_bool_104 (Nat.modulo (Z.to_nat num) 10)%nat = false).
  { pose proof (odd_digit_helper num Hpos) as Hodd.
    assert (Hcontra : odd_digit_bool_104 (Nat.modulo (Z.to_nat num) 10)%nat = true -> False).
    { intro Htrue. apply (proj1 Hodd) in Htrue. lia. }
    destruct (odd_digit_bool_104 (Nat.modulo (Z.to_nat num) 10)).
    - exfalso. apply Hcontra. reflexivity.
    - reflexivity. }
  rewrite Heven_digit. rewrite andb_false_l. discriminate.
Qed.

Lemma odd_digit_iff : forall num, 0 < num -> num mod 2 <> 0 ->
  (only_odd_digits num <-> only_odd_digits (num / 10)).
Proof.
  intros num Hpos Hmod. unfold only_odd_digits.
  rewrite hoo_bool_cons; [|apply Z2nat_pos; exact Hpos].
  rewrite <- Z2nat_div10 by lia.
  assert (Hodd : odd_digit_bool_104 (Nat.modulo (Z.to_nat num) 10)%nat = true).
  { apply (proj2 (odd_digit_helper num Hpos)). exact Hmod. }
  rewrite Hodd. simpl. split; intros H; exact H.
Qed.

Lemma only_not_even : forall n, only_odd_digits n -> has_even_digit n -> False.
Proof.
  intros n Hodd Hev. unfold only_odd_digits, has_even_digit in *.
  rewrite bool_complement in Hev. apply Hev. exact Hodd.
Qed.

Lemma not_only_even : forall n, (only_odd_digits n -> False) -> has_even_digit n.
Proof.
  intros n Hnot. unfold has_even_digit. rewrite bool_complement. exact Hnot.
Qed.

Lemma scan_u_01 : forall n num u, odd_digit_scan_state n num u -> u = 0 \/ u = 1.
Proof.
  intros n num u H. induction H.
  - right. reflexivity.
  - left. reflexivity.
  - right. reflexivity.
Qed.

Lemma scan_state_aux : forall n num u, odd_digit_scan_state n num u ->
  (u = 1 -> (only_odd_digits num <-> only_odd_digits n)) /\ 
  (u = 0 -> has_even_digit n).
Proof.
  intros n num u Hscan.
  induction Hscan as [Ho | m Hprev IH Hpos Hmod | m Hprev IH Hpos Hmod].
  - split.
    + intro H. reflexivity.
    + lia.
  - split.
    + lia.
    + intro H0.
      destruct IH as [IH1 _].
      pose proof (IH1 eq_refl) as Hiff.
      assert (Hev : has_even_digit m) by (apply even_digit_has_even; auto).
      apply not_only_even. intro Hodd_n.
      assert (Hodd_m : only_odd_digits m) by (apply (proj2 Hiff); exact Hodd_n).
      exact (only_not_even m Hodd_m Hev).
  - split.
    + intro H1.
      destruct IH as [IH1 _].
      pose proof (IH1 eq_refl) as Hiff_prev.
      assert (Hiff_step : only_odd_digits m <-> only_odd_digits (m / 10)).
      { apply odd_digit_iff; auto. }
      split; intros H.
      * apply Hiff_prev. apply Hiff_step. exact H.
      * apply Hiff_step. apply Hiff_prev. exact H.
    + lia.
Qed.

Lemma scan_to_only_odd : forall n, 0 < n -> odd_digit_scan_state n 0 1 -> only_odd_digits n.
Proof.
  intros n Hnpos Hscan. destruct (scan_state_aux n 0 1 Hscan) as [H1 _].
  apply H1. reflexivity. exact only_odd_digits_zero.
Qed.

Lemma scan_to_has_even : forall n num, 0 < n -> odd_digit_scan_state n num 0 -> has_even_digit n.
Proof.
  intros n num Hnpos Hscan. destruct (scan_state_aux n num 0 Hscan) as [_ H2].
  apply H2. reflexivity.
Qed.

Lemma div10_nonneg : forall num, 0 <= num -> 0 <= num / 10.
Proof.
  intros num Hn. pose proof (Z.mod_pos_bound num 10 ltac:(lia)) as Hmb.
  pose proof (Z.div_mod num 10 ltac:(lia)) as Hdm. lia.
Qed.

(* === p104 helper lemmas === *)

Lemma filter_odd_digits_app : forall l1 l2,
  filter_odd_digits (l1 ++ l2) = filter_odd_digits l1 ++ filter_odd_digits l2.
Proof.
  induction l1; intros l2; simpl.
  - reflexivity.
  - destruct (has_only_odd_digits_bool (Z.to_nat a)) eqn:E; simpl; rewrite IHl1; reflexivity.
Qed.

Lemma filter_odd_digits_cons_true : forall x, only_odd_digits x -> 
  filter_odd_digits (x :: nil) = x :: nil.
Proof.
  intros x Hx. simpl. unfold only_odd_digits in Hx. rewrite Hx. reflexivity.
Qed.

Lemma filter_odd_digits_cons_false : forall x, has_even_digit x -> 
  filter_odd_digits (x :: nil) = nil.
Proof.
  intros x Hx. simpl. unfold has_even_digit in Hx. rewrite Hx. reflexivity.
Qed.

Lemma map_Z2nat_filter : forall l,
  map Z.to_nat (filter_odd_digits l) = filter_odd_digits_nat (map Z.to_nat l).
Proof.
  induction l; simpl.
  - reflexivity.
  - destruct (has_only_odd_digits_bool (Z.to_nat a)) eqn:E.
    + simpl. f_equal. exact IHl.
    + simpl. exact IHl.
Qed.

Lemma Forall_lookup : forall (P : Z -> Prop) l i,
  Forall P l -> 0 <= i -> i < Zlength l -> P (Znth i l 0).
Proof.
  intros P l. induction l as [|a l IHl]; intros i Hfa Hi Hlt.
  - exfalso. assert (Zlength (@nil Z) = 0) by reflexivity. rewrite H in Hlt. lia.
  - simpl in Hfa. destruct Hfa as [Hp Ht].
    simpl in Hlt.
    destruct (Z.eq_dec i 0) as [Heq | Hneq].
    + subst. rewrite Znth0_cons. exact Hp.
    + assert (Hpos : 0 < i) by lia.
      assert (Hstep : Znth i (a :: l) 0 = Znth (i - 1) l 0).
      { apply Znth_cons. exact Hpos. }
      rewrite Hstep.
      apply IHl; [exact Ht | lia | lia].
Qed.

(* === VC PROOFS === *)

Lemma proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Proof.
  pre_process.
  left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply odd_scan_init. exact H0.
    + lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_3_1 : has_only_odd_digits_int_entail_wit_3_1.
Proof.
  pre_process.
  right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. apply div10_nonneg. exact H4.
    + dump_pre_spatial.
      apply odd_scan_even; [exact H5 | exact H1 | exact H].
    + dump_pre_spatial.
      assert (Hscan : odd_digit_scan_state value_pre (num / 10) 0).
      { apply odd_scan_even; [exact H5 | exact H1 | exact H]. }
      apply scan_to_has_even; [exact H2 | exact Hscan].
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_3_2 : has_only_odd_digits_int_entail_wit_3_2.
Proof.
  pre_process.
  right.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. apply div10_nonneg. exact H4.
    + dump_pre_spatial.
      apply odd_scan_even; [exact H5 | exact H1 | exact H].
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_3_3 : has_only_odd_digits_int_entail_wit_3_3.
Proof.
  pre_process.
  left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. apply div10_nonneg. exact H4.
    + dump_pre_spatial.
      apply odd_scan_odd; [exact H5 | exact H1 | exact H].
    + dump_pre_spatial. exact H0.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_3_4 : has_only_odd_digits_int_entail_wit_3_4.
Proof.
  pre_process.
  left.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. apply div10_nonneg. exact H4.
    + dump_pre_spatial.
      apply odd_scan_odd; [exact H5 | exact H1 | exact H].
    + dump_pre_spatial. exact H0.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  pose proof (scan_u_01 value_pre num u H3) as [Hu | Hu].
  - right.
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial. exact Hu.
      * dump_pre_spatial. exact H4.
  - assert (Hnum0 : num = 0) by lia.
    rewrite Hnum0 in H3.
    left.
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. apply scan_to_only_odd; [exact H0 | exact H3].
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  pose proof (scan_u_01 value_pre num u H3) as [Hu | Hu].
  - exfalso. exact (H4 Hu).
  - assert (Hnum0 : num = 0) by lia.
    left.
    split_pure_spatial.
    + cancel.
    + split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial.
        rewrite Hnum0, Hu in H3.
        apply scan_to_only_odd; [exact H0 | exact H3].
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - sep_apply_l_atomic (undef_full_to_undef_seg retval_2 x_size_pre).
    rewrite (seg_empty retval_2 0 0).
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial.
      unfold unique_digits_prefix.
      rewrite Zlength_nil. split.
      * lia.
      * simpl. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ [Znth i input_l 0]).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
      rewrite H8. lia.
    + dump_pre_spatial.
      unfold unique_digits_prefix.
      assert (Hi_lt : i < Zlength input_l) by (rewrite H7; exact H1).
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by exact Hi_lt.
        rewrite filter_odd_digits_app.
        destruct H14 as [_ Hout_eq].
        rewrite Hout_eq.
        rewrite filter_odd_digits_cons_true.
        + reflexivity.
        + exact H0.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      unfold unique_digits_prefix.
      assert (Hi_lt : i < Zlength input_l) by (rewrite H7; exact H1).
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by exact Hi_lt.
        rewrite filter_odd_digits_app.
        destruct H14 as [_ Hout_eq].
        rewrite Hout_eq.
        rewrite filter_odd_digits_cons_false.
        + rewrite app_nil_r. reflexivity.
        + exact H0.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_104_spec.
      assert (Hi_len : i = Zlength input_l) by lia.
      assert (Hout : output_l_2 = filter_odd_digits input_l).
      { destruct H18 as [_ Hout_eq].
        rewrite Hi_len in Hout_eq.
        rewrite (sublist_self input_l (Zlength input_l)) in Hout_eq by reflexivity.
        exact Hout_eq. }
      assert (Hsib : sorted_int_list_by 1 sorted_l) by exact H8.
      unfold sorted_int_list_by in Hsib.
      destruct (Z.eqb 1 0) eqn:E; [discriminate | simpl in Hsib].
      pose proof (Hsib output_l_2 H7) as Heq.
      rewrite Heq.
      f_equal.
      rewrite map_Z2nat_filter.
      rewrite Hout.
      reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_lt : i < Zlength input_l) by (rewrite H6; exact H0).
    pose proof (Forall_lookup (fun n => 0 < n < INT_MAX) input_l i H2 H7 Hi_lt) as Hb.
    destruct Hb as [Hpos Hbound]. exact Hbound.
  - dump_pre_spatial.
    assert (Hi_lt : i < Zlength input_l) by (rewrite H6; exact H0).
    pose proof (Forall_lookup (fun n => 0 < n < INT_MAX) input_l i H2 H7 Hi_lt) as Hb.
    destruct Hb as [Hpos Hbound]. exact Hpos.
Qed.
