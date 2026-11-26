Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import Coq.ZArith.Znat.

Require Import Recdef.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p084_solve binary_digits_lib base_conversion_lib.
Local Open Scope sac.
Import ListNotations.

Section DecimalHelpers.

Lemma decimal_sum_state_init (n : Z) :
  0 <= n -> decimal_sum_state n n 0.
Proof.
  intros Hn.
  unfold decimal_sum_state, decimal_digit_sum.
  repeat split; try lia.
  exists (Z.to_nat n).
  split; [lia|].
  reflexivity.
Qed.

Lemma decimal_digit_sum_fuel_zero (fuel : nat) :
  decimal_digit_sum_fuel fuel 0 = 0.
Proof.
  induction fuel as [|fuel' IH]; simpl; auto.
Qed.

Lemma decimal_digit_sum_fuel_step (fuel : nat) (x : Z) :
  (Z.to_nat x <= S fuel)%nat ->
  0 < x ->
  decimal_digit_sum_fuel (S fuel) x =
  Z.rem x 10 + decimal_digit_sum_fuel fuel (Z.quot x 10).
Proof.
  intros Hfuel Hx.
  simpl. destruct (Z.leb x 0) eqn:E.
  - apply Z.leb_le in E. lia.
  - reflexivity.
Qed.

Lemma Z_to_nat_quot_le (x : Z) (fuel : nat) :
  0 < x ->
  (Z.to_nat x <= S fuel)%nat ->
  (Z.to_nat (Z.quot x 10) <= fuel)%nat.
Proof.
  intros Hx Hfuel.
  assert (H1: 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
  assert (H2: Z.quot x 10 < x) by (apply Z.quot_lt; lia).
  assert (Hnat: (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat).
  { apply Z2Nat.inj_lt; lia. }
  lia.
Qed.

Lemma add_le_mul10 (q r : Z) : 0 <= q -> 0 <= r -> q + r <= 10 * q + r.
Proof. lia. Qed.

Lemma rem_quot_le_x (x : Z) : 0 < x -> Z.rem x 10 + Z.quot x 10 <= x.
Proof.
  intros Hx.
  assert (Heq: x = 10 * Z.quot x 10 + Z.rem x 10) by (apply Z.quot_rem').
  rewrite Heq at 3.
  rewrite Z.add_comm.
  assert (Hq: 0 <= Z.quot x 10) by (apply Z.quot_pos; lia).
  assert (Hr: 0 <= Z.rem x 10) by (apply Z.rem_nonneg; lia).
  apply (add_le_mul10 (Z.quot x 10) (Z.rem x 10)); auto.
Qed.

Lemma decimal_sum_state_step (n x sum : Z) :
  0 < x ->
  decimal_sum_state n x sum ->
  decimal_sum_state n (Z.quot x 10) (sum + Z.rem x 10).
Proof.
  intros Hx H.
  unfold decimal_sum_state in *.
  destruct H as (H1 & H2 & H3 & fuel & Hfuel & Heq).
  destruct fuel as [|fuel']; [exfalso;
    assert (HZ: Z.to_nat x = 0%nat) by lia;
    assert (Hx0: x = 0) by (rewrite <- (Z2Nat.id x) by lia; rewrite HZ; reflexivity);
    lia|].
  split; [apply Z.quot_pos; lia|].
  split; [assert (0 <= Z.rem x 10) by (apply Z.rem_nonneg; lia); lia|].
  split.
  - assert (Hle: Z.rem x 10 + Z.quot x 10 <= x) by (apply rem_quot_le_x; lia).
    assert (Hsum: sum + (Z.rem x 10 + Z.quot x 10) <= sum + x) by lia.
    rewrite Z.add_assoc in Hsum.
    apply Z.le_trans with (m := sum + x); [exact Hsum | exact H3].
  - exists fuel'.
    split.
    + apply Z_to_nat_quot_le; auto.
    + rewrite decimal_digit_sum_fuel_step in Heq; auto.
      rewrite Z.add_assoc in Heq.
      exact Heq.
Qed.

Lemma decimal_sum_state_exit (n x sum : Z) :
  x <= 0 -> 0 <= x -> decimal_sum_state n x sum -> sum = decimal_digit_sum n.
Proof.
  intros Hx1 Hx2 H.
  unfold decimal_sum_state in H.
  destruct H as (_ & _ & _ & fuel & _ & Heq).
  assert (Hx0: x = 0) by (apply Z.le_antisymm; auto).
  rewrite Hx0 in Heq.
  unfold decimal_digit_sum.
  rewrite decimal_digit_sum_fuel_zero in Heq.
  rewrite Z.add_0_r in Heq.
  exact Heq.
Qed.

Lemma decimal_digit_sum_fuel_nonneg (fuel : nat) (n : Z) :
  0 <= n -> 0 <= decimal_digit_sum_fuel fuel n.
Proof.
  revert n. induction fuel as [|fuel' IH]; intros n Hn.
  - simpl. lia.
  - simpl. destruct (Z.leb n 0) eqn:E.
    + apply Z.leb_le in E. lia.
    + assert (0 <= Z.rem n 10) by (apply Z.rem_nonneg; lia).
      assert (0 <= decimal_digit_sum_fuel fuel' (Z.quot n 10)) by (apply IH; apply Z.quot_pos; lia).
      lia.
Qed.

Lemma decimal_digit_sum_fuel_pos (fuel : nat) (n : Z) :
  0 <= n -> (Z.to_nat n <= fuel)%nat -> 0 < n -> decimal_digit_sum_fuel fuel n > 0.
Proof.
  intros Hn Hfuel Hpos.
  revert n Hn Hfuel Hpos.
  induction fuel as [|fuel' IH].
  - intros n Hn Hfuel Hpos. exfalso. assert (HZ: Z.to_nat n = 0%nat) by lia.
    assert (Hn0: n = 0) by (rewrite <- (Z2Nat.id n) by lia; rewrite HZ; reflexivity).
    rewrite Hn0 in Hpos. apply Z.lt_irrefl in Hpos. exact Hpos.
  - intros n Hn Hfuel Hpos. simpl. destruct (Z.leb n 0) eqn:E.
    + apply Z.leb_le in E. lia.
    + assert (Hrem: 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      assert (Hquot: 0 <= Z.quot n 10) by (apply Z.quot_pos; lia).
      destruct (Z.eq_dec (Z.rem n 10) 0) as [Hrem0 | Hremn0].
      * assert (Hn10: n = 10 * (Z.quot n 10)).
        { assert (Hqr: n = 10 * (Z.quot n 10) + Z.rem n 10) by (apply Z.quot_rem'; lia).
          rewrite Hrem0 in Hqr. rewrite Z.add_0_r in Hqr. exact Hqr. }
        assert (0 < Z.quot n 10).
        { destruct (Z.eq_dec (Z.quot n 10) 0) as [Hq0 | Hqn0].
          - rewrite Hq0 in Hn10. lia.
          - assert (0 <= Z.quot n 10) by (apply Z.quot_pos; lia). lia. }
        rewrite Hrem0. apply (IH (Z.quot n 10)); [auto | apply Z_to_nat_quot_le; auto | auto].
      * assert (Hnonneg: 0 <= decimal_digit_sum_fuel fuel' (Z.quot n 10)) by (apply decimal_digit_sum_fuel_nonneg; lia).
        lia.
Qed.

Lemma decimal_digit_sum_positive (n : Z) :
  0 < n -> decimal_digit_sum n > 0.
Proof.
  intros Hn.
  unfold decimal_digit_sum.
  apply decimal_digit_sum_fuel_pos; lia.
Qed.

End DecimalHelpers.

Lemma Zlength_repeat_Z (x : Z) (n : Z) : 0 <= n -> Zlength (repeat_Z x n) = n.
Proof.
  intros Hn.
  unfold repeat_Z.
  rewrite Zlength_correct.
  rewrite repeat_length.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma cons_repeat_app_last {A:Type} (x:A) (m:nat) : x :: repeat x m = (repeat x m ++ [x])%list.
Proof.
  induction m as [|m' IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma repeat_Z_last (x n : Z) : 0 < n -> repeat_Z x n = (repeat_Z x (n - 1) ++ [x])%list.
Proof.
  intros Hn.
  unfold repeat_Z.
  rewrite Z2Nat.inj_sub by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  destruct (Z.to_nat n) as [|m] eqn:Hm.
  - exfalso. assert (Hn0: n = 0).
    { rewrite <- (Z2Nat.id n) by lia. rewrite Hm. reflexivity. }
    lia.
  - simpl. rewrite Nat.sub_0_r. apply cons_repeat_app_last.
Qed.

Lemma replace_Znth_repeat_last (x v n : Z) :
  0 < n -> replace_Znth (n - 1) v (repeat_Z x n) = (repeat_Z x (n - 1) ++ [v])%list.
Proof.
  intros Hn.
  assert (Hn1: 0 <= n - 1) by lia.
  rewrite repeat_Z_last by lia.
  rewrite replace_Znth_app_r by (rewrite Zlength_repeat_Z by lia; lia).
  rewrite Zlength_repeat_Z in * by lia.
  replace (n - 1 - (n - 1)) with 0 by lia.
  rewrite replace_Znth_nothing by (rewrite Zlength_repeat_Z by lia; lia).
  unfold replace_Znth, replace_nth. simpl. reflexivity.
Qed.

Section BinaryHelpers.

Lemma binary_count_state_start (orig : Z) :
  0 <= orig -> binary_count_state orig orig 0.
Proof.
  intros Horig.
  unfold binary_count_state, base_count_state.
  repeat split; try lia.
Qed.

Lemma base_digits_pos_step (n : Z) :
  0 < n ->
  base_digits_pos n 2 = (base_digits_pos (Z.quot n 2) 2 ++ [48 + (n mod 2)])%list.
Proof.
  intros Hn.
  unfold base_digits_pos at 1.
  destruct (Z.leb n 0) eqn:En; [apply Z.leb_le in En; lia|].
  rewrite base_digits_equation.
  simpl.
  destruct (Z.leb n 0) eqn:En2; [lia|].
  destruct (Z.ltb n 2) eqn:Elt.
  - assert (Hn1: n = 1) by lia. subst.
    unfold base_digits_pos. simpl. reflexivity.
  - rewrite <- (Z.quot_div_nonneg n 2) by lia.
    assert (0 < Z.quot n 2) by (apply Z.quot_str_pos; lia).
    unfold base_digits_pos.
    destruct (Z.leb (Z.quot n 2) 0) eqn:Eq; [lia|].
    reflexivity.
Qed.

Lemma Zlength_base_digits_pos_step (t : Z) :
  0 < t ->
  Zlength (base_digits_pos t 2) = Zlength (base_digits_pos (Z.quot t 2) 2) + 1.
Proof.
  intros Ht.
  rewrite base_digits_pos_step by lia.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  reflexivity.
Qed.

Lemma Zlength_base_digits_pos_pos (n : Z) :
  0 < n -> 1 <= Zlength (base_digits_pos n 2).
Proof.
  intros Hn.
  rewrite base_digits_pos_step by lia.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  rewrite Zlength_correct.
  replace 1 with (0 + 1) by lia.
  apply Z.add_le_mono.
  - apply Nat2Z.is_nonneg.
  - lia.
Qed.

Lemma Zlength_base_digits_pos_le_orig (n : Z) :
  0 < n -> Zlength (base_digits_pos n 2) <= n.
Proof.
  intros Hn.
  unfold base_digits_pos.
  destruct (Z.leb n 0) eqn:E; [apply Z.leb_le in E; lia|].
  functional induction (base_digits n 2).
  all: repeat match goal with
       | H : (?a <=? ?b)%Z = true |- _ => apply Z.leb_le in H
       | H : (?a <=? ?b)%Z = false |- _ => apply Z.leb_gt in H
       | H : (?a <? ?b)%Z = true |- _ => apply Z.ltb_lt in H
       | H : (?a <? ?b)%Z = false |- _ => apply Z.ltb_nlt in H
       end.
  - rewrite Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    assert (Hq: Zlength (base_digits_pos (Z.quot n 2) 2) <= Z.quot n 2) by (apply IH; lia).
    assert (Hqr: n = 2 * Z.quot n 2 + Z.rem n 2) by (apply Z.quot_rem'; lia).
    assert (0 <= Z.rem n 2 < 2) by (apply Z.rem_bound_pos; lia).
    lia.
Qed.

Lemma binary_count_state_step (orig t bits : Z) :
  0 < t ->
  binary_count_state orig t bits ->
  binary_count_state orig (Z.quot t 2) (bits + 1).
Proof.
  intros Ht H.
  unfold binary_count_state, base_count_state in *.
  destruct H as (H1 & H2 & H3).
  repeat split.
  - apply Z.quot_pos; lia.
  - lia.
  - rewrite Zlength_base_digits_pos_step in H3 by lia. lia.
Qed.

Lemma binary_fill_full_state_init (orig : Z) :
  0 < orig ->
  let total := Zlength (base_digits_pos orig 2) in
  binary_fill_full_state orig orig total (repeat_Z 0 total).
Proof.
  intros Horig total.
  unfold binary_fill_full_state, base_fill_full_state, base_fill_state.
  exists [].
  unfold total.
  split.
  - repeat split.
    + apply Z.lt_le_incl; exact Horig.
    + apply Zlength_nonneg.
    + unfold base_digits_pos. destruct (Z.leb orig 0) eqn:E; [apply Z.leb_le in E; lia|].
      rewrite app_nil_r. reflexivity.
  - rewrite app_nil_r. reflexivity.
Qed.
Lemma base_digits_pos_step_alt (n : Z) :
  0 < n ->
  base_digits n 2 = (base_digits_pos (Z.quot n 2) 2 ++ [48 + (n mod 2)])%list.
Proof.
  intros Hn.
  rewrite <- base_digits_pos_step by lia.
  unfold base_digits_pos.
  destruct (Z.leb n 0) eqn:E; [apply Z.leb_le in E; lia|].
  reflexivity.
Qed.

Lemma binary_fill_full_state_step (orig num bits : Z) (out_l : list Z) :
  0 < num ->
  0 < bits ->
  binary_fill_full_state orig num bits out_l ->
  binary_fill_full_state orig (Z.quot num 2) (bits - 1)
    (replace_Znth (bits - 1) (48 + (num mod 2)) out_l).
Proof.
  intros Hnum Hbits H.
  unfold binary_fill_full_state, base_fill_full_state, base_fill_state in *.
  destruct H as [suffix [Hstate Hout]].
  destruct Hstate as (Hn1 & Hn2 & Hdigits & Hdigits_eq).
  assert (Hnum_pos: 0 < num) by lia.
  assert (Hrec: base_digits orig 2 = List.app (base_digits_pos (Z.quot num 2) 2) (cons (48 + (num mod 2)) suffix)).
  { rewrite Hdigits_eq.
    rewrite base_digits_pos_step by lia.
    rewrite <- app_assoc.
    reflexivity. }
  exists ((48 + (num mod 2)) :: suffix).
  split.
  - repeat split.
    + apply Z.quot_pos; lia.
    + lia.
    + rewrite Zlength_base_digits_pos_step in Hdigits by exact Hnum.
      lia.
    + exact Hrec.
  - rewrite Hout.
    assert (Hbits_pos: 0 < bits) by lia.
    rewrite replace_Znth_app_l by (try lia; try rewrite Zlength_repeat_Z by lia; lia).
    rewrite replace_Znth_repeat_last by lia.
    rewrite <- app_assoc.
    reflexivity.
Qed.

Lemma binary_fill_full_state_finish (orig : Z) (out_l : list Z) :
  binary_fill_full_state orig 0 0 out_l -> out_l = base_digits orig 2.
Proof.
  intros H.
  unfold binary_fill_full_state, base_fill_full_state, base_fill_state in H.
  destruct H as [suffix [Hstate Hout]].
  destruct Hstate as (_ & _ & Hdigits & Hdigits_eq).
  rewrite Hout.
  simpl.
  unfold base_digits_pos in Hdigits_eq.
  destruct (Z.leb 0 0) eqn:E; simpl in Hdigits_eq;
    [ rewrite Hdigits_eq; reflexivity | lia ].
Qed.

Lemma base_digits_char_range (n : Z) :
  Forall (fun c => 48 <= c <= 49) (base_digits n 2).
Proof.
  remember 2 as base eqn:Hbase.
  functional induction (base_digits n base).
  all: repeat match goal with
       | H : (?a <=? ?b)%Z = true |- _ => apply Z.leb_le in H
       | H : (?a <=? ?b)%Z = false |- _ => apply Z.leb_gt in H
       | H : (?a <? ?b)%Z = true |- _ => apply Z.ltb_lt in H
       | H : (?a <? ?b)%Z = false |- _ => apply Z.ltb_nlt in H
       end.
  - constructor; [lia|constructor].
  - constructor; [lia|constructor].
  - constructor; [lia|constructor].
  - apply Forall_app. split; auto.
    assert (Hmod: 0 <= n mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    constructor; [lia|constructor].
Qed.

Lemma Forall_Znth {A : Type} (P : A -> Prop) (l : list A) (i : Z) (d : A) :
  Forall P l -> 0 <= i < Zlength l -> P (Znth i l d).
Proof.
  intros HF Hi.
  rewrite Forall_forall in HF.
  apply HF.
  apply nth_In.
  destruct Hi as [Hi0 Hi1].
  rewrite <- (Z2Nat.id i) in Hi1 by lia.
  rewrite Zlength_correct in Hi1.
  apply Z2Nat.inj_lt in Hi1; lia.
Qed.

Lemma base_digits_all_nonzero (n : Z) (k : Z) :
  0 <= k < Zlength (base_digits n 2) ->
  Znth k (base_digits n 2) 0 <> 0.
Proof.
  intros Hk.
  pose proof (base_digits_char_range n).
  apply Forall_Znth with (i := k) (d := 0) in H; try lia.
Qed.

Lemma signed_last_nbits_8_eq (v : Z) :
  48 <= v <= 49 -> signed_last_nbits v 8 = v.
Proof.
  intros Hv.
  apply signed_last_nbits_eq; lia.
Qed.

Lemma problem_84_spec_base_digits (N : Z) (out_l : list Z) :
  out_l = base_digits (decimal_digit_sum N) 2 -> problem_84_spec N out_l.
Proof.
  intros H. unfold problem_84_spec. rewrite H. reflexivity.
Qed.

End BinaryHelpers.
