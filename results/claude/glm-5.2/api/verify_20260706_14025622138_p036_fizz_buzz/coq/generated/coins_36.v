Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Lists.List.
Import ListNotations.

Open Scope Z_scope.

(* ===== count_digit7 : count digit '7' in decimal representation of a non-negative Z ===== *)
(* For n <= 46340, 5 decimal digits suffice. *)

Definition digit_at (k : Z) (pos : nat) : Z :=
  Z.modulo (Z.div k (Z.pow 10 (Z.of_nat pos))) 10.

Definition digit7_at (k : Z) (pos : nat) : Z :=
  if Z.eqb (digit_at k pos) 7 then 1 else 0.

Definition count_digit7 (k : Z) : Z :=
  digit7_at k 0 + digit7_at k 1 + digit7_at k 2 + digit7_at k 3 + digit7_at k 4.

(* ===== fizzbuzz_upto : sum of count_digit7(j) for 0 <= j < n, j divisible by 11 or 13 ===== *)

Definition fizzbuzz_term (j : Z) : Z :=
  if Z.eqb (Z.modulo j 11) 0 then count_digit7 j
  else if Z.eqb (Z.modulo j 13) 0 then count_digit7 j
  else 0.

Fixpoint fizzbuzz_upto_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S m => fizzbuzz_upto_nat m + fizzbuzz_term (Z.of_nat m)
  end.

Definition fizzbuzz_upto (n : Z) : Z :=
  if (n <=? 0)%Z then 0 else fizzbuzz_upto_nat (Z.to_nat n).

(* ===== problem_36_spec_z ===== *)

Definition problem_36_spec_z (n : Z) (output : Z) : Prop :=
  output = fizzbuzz_upto n.

(* ===== Key lemmas ===== *)

Lemma digit_at_0 : forall k, digit_at k 0 = Z.modulo k 10.
Proof. intros. unfold digit_at. rewrite Z.pow_0_r, Z.div_1_r. reflexivity. Qed.

Lemma digit_at_div : forall k pos, 0 <= k -> digit_at (Z.div k 10) pos = digit_at k (S pos).
Proof.
  intros k pos Hk. unfold digit_at.
  rewrite Nat2Z.inj_succ.
  rewrite Z.div_div by lia.
  rewrite <- Z.pow_succ_r by lia.
  reflexivity.
Qed.

(* digit_at is 0 when the number is too small to have that digit *)
Lemma digit_at_small : forall k pos, 0 <= k -> k < Z.pow 10 (Z.of_nat pos) -> digit_at k pos = 0.
Proof.
  intros k pos Hk Hlt. unfold digit_at.
  assert (Hpow : 0 < Z.pow 10 (Z.of_nat pos)).
  { destruct pos; simpl; lia. }
  assert (Hdiv : Z.div k (Z.pow 10 (Z.of_nat pos)) = 0).
  { apply Z.div_small. exact (conj Hk Hlt). }
  rewrite Hdiv. apply Z.mod_0_l. lia.
Qed.

Lemma count_digit7_0 : count_digit7 0 = 0.
Proof.
  unfold count_digit7, digit7_at, digit_at.
  assert (H : forall pos : nat, Z.modulo (Z.div Z0 (Z.pow 10 (Z.of_nat pos))) 10 = 0%Z).
  { intros. reflexivity. }
  rewrite (H 0%nat), (H 1%nat), (H 2%nat), (H 3%nat), (H 4%nat).
  reflexivity.
Qed.

Lemma count_digit7_rec : forall q, 0 <= q -> q <= 99999 ->
  count_digit7 q = (if Z.eqb (Z.modulo q 10) 7 then 1 else 0) + count_digit7 (Z.div q 10).
Proof.
  intros q Hq Hqbd.
  unfold count_digit7, digit7_at.
  rewrite digit_at_0.
  rewrite (digit_at_div q 0 Hq).
  rewrite (digit_at_div q 1 Hq).
  rewrite (digit_at_div q 2 Hq).
  rewrite (digit_at_div q 3 Hq).
  (* The remaining digit_at (q/10) 4 needs to be 0 since q/10 <= 9999 < 10^4 *)
  assert (Hqd : 0 <= Z.div q 10).
  { apply Z.div_pos; lia. }
  assert (Hqd4 : digit_at (Z.div q 10) 4 = 0).
  { apply digit_at_small; [assumption | ].
    change (Z.pow 10 (Z.of_nat 4)) with 10000%Z.
    assert (Hdiv_eq : q = 10 * (Z.div q 10) + Z.modulo q 10) by (apply Z.div_mod; lia).
    assert (Hmod : 0 <= Z.modulo q 10) by (apply Z.mod_pos_bound; lia).
    nia. }
  rewrite Hqd4. simpl. lia.
Qed.

(* Z.rem = Z.modulo and Z.quot = Z.div for non-negative args *)
Lemma quot_eq_div : forall x y, 0 <= x -> 0 < y -> Z.quot x y = Z.div x y.
Proof.
  intros x y Hx Hy.
  assert (Hne : y <> 0) by lia.
  pose proof (Z.div_mod x y Hne) as Hdm.
  pose proof (Z.quot_rem x y Hne) as Hqr.
  pose proof (Z.mod_pos_bound x y Hy) as Hmod.
  pose proof (Z.rem_bound_pos x y Hx Hy) as Hrem.
  pose proof (Z.div_pos x y Hx Hy) as Hd.
  pose proof (Z.quot_pos x y Hx Hy) as Hq.
  assert (Hdiff : y * (Z.div x y - Z.quot x y) = Z.rem x y - Z.modulo x y) by nia.
  destruct (Z_lt_le_dec (Z.div x y) (Z.quot x y)) as [Hlt | Hge].
  - exfalso. assert (Z.div x y - Z.quot x y <= -1) by lia.
    assert (y * (Z.div x y - Z.quot x y) <= -y) by nia. lia.
  - destruct (Z_lt_le_dec (Z.quot x y) (Z.div x y)) as [Hlt2 | Hge2].
    + exfalso. assert (Z.quot x y - Z.div x y <= -1) by lia.
      assert (y * (Z.div x y - Z.quot x y) >= y) by nia. lia.
    + lia.
Qed.

Lemma rem_eq_mod : forall x y, 0 <= x -> 0 < y -> Z.rem x y = Z.modulo x y.
Proof.
  intros x y Hx Hy.
  assert (Hne : y <> 0) by lia.
  pose proof (Z.div_mod x y Hne) as Hdm.
  pose proof (Z.quot_rem x y Hne) as Hqr.
  pose proof (quot_eq_div x y Hx Hy) as Hqd.
  nia.
Qed.

(* count_digit7 recurrence using Z.rem/Z.quot (matching QCP notation) *)
Lemma count_digit7_rec_rem : forall q, 0 <= q -> q <= 99999 ->
  count_digit7 q = (if Z.eqb (Z.rem q 10) 7 then 1 else 0) + count_digit7 (Z.quot q 10).
Proof.
  intros q Hq Hqbd.
  rewrite count_digit7_rec by assumption.
  rewrite (rem_eq_mod q 10) by lia.
  rewrite (quot_eq_div q 10) by lia.
  reflexivity.
Qed.

Lemma count_digit7_0_rem : count_digit7 0 = 0.
Proof. exact count_digit7_0. Qed.

Lemma count_digit7_nonneg : forall q, 0 <= count_digit7 q.
Proof.
  intros q. unfold count_digit7, digit7_at.
  destruct (Z.eqb (digit_at q 0) 7); destruct (Z.eqb (digit_at q 1) 7);
  destruct (Z.eqb (digit_at q 2) 7); destruct (Z.eqb (digit_at q 3) 7);
  destruct (Z.eqb (digit_at q 4) 7); lia.
Qed.

Lemma count_digit7_bound5 : forall q, count_digit7 q <= 5.
Proof.
  intros q. unfold count_digit7, digit7_at.
  destruct (Z.eqb (digit_at q 0) 7); destruct (Z.eqb (digit_at q 1) 7);
  destruct (Z.eqb (digit_at q 2) 7); destruct (Z.eqb (digit_at q 3) 7);
  destruct (Z.eqb (digit_at q 4) 7); lia.
Qed.

Lemma mod0_10 : Z.modulo 0 10 = 0.
Proof. apply Z.mod_0_l. lia. Qed.

Lemma count_digit7_le_q : forall q, 0 <= q -> count_digit7 q <= q.
Proof.
  intros q Hq.
  destruct (Z.leb 5 q) eqn:Hle5.
  - apply Z.leb_le in Hle5.
    pose proof (count_digit7_bound5 q). lia.
  - apply Z.leb_gt in Hle5.
    (* 0 <= q < 5: all digits 0 except possibly first, but q < 7 so first digit isn't 7 *)
    unfold count_digit7, digit7_at, digit_at.
    assert (Hp0 : Z.pow 10 (Z.of_nat 0) = 1) by reflexivity.
    assert (Hp1 : Z.pow 10 (Z.of_nat 1) = 10) by reflexivity.
    assert (Hp2 : Z.pow 10 (Z.of_nat 2) = 100) by reflexivity.
    assert (Hp3 : Z.pow 10 (Z.of_nat 3) = 1000) by reflexivity.
    assert (Hp4 : Z.pow 10 (Z.of_nat 4) = 10000) by reflexivity.
    rewrite !Hp0, !Hp1, !Hp2, !Hp3, !Hp4.
    rewrite Z.div_1_r.
    assert (Hmod0 : Z.modulo q 10 = q) by (apply Z.mod_small; split; [assumption | lia]).
    rewrite Hmod0.
    assert (Hd1 : Z.div q 10 = 0) by (apply Z.div_small; split; [assumption | lia]).
    assert (Hd2 : Z.div q 100 = 0) by (apply Z.div_small; split; [assumption | lia]).
    assert (Hd3 : Z.div q 1000 = 0) by (apply Z.div_small; split; [assumption | lia]).
    assert (Hd4 : Z.div q 10000 = 0) by (apply Z.div_small; split; [assumption | lia]).
    rewrite Hd1, Hd2, Hd3, Hd4.
    rewrite !mod0_10.
    assert (q < 7%Z) by lia.
    assert (Hqne7 : q <> 7%Z) by lia.
    assert (H0ne7 : (0%Z) <> 7%Z) by lia.
    rewrite (proj2 (Z.eqb_neq q 7) Hqne7).
    rewrite !(proj2 (Z.eqb_neq 0%Z 7%Z) H0ne7).
    simpl. lia.
Qed.

Lemma fizzbuzz_upto_0 : fizzbuzz_upto 0 = 0.
Proof. unfold fizzbuzz_upto. rewrite Z.leb_refl. reflexivity. Qed.

Lemma fizzbuzz_upto_succ : forall i, 0 <= i -> fizzbuzz_upto (i + 1) = fizzbuzz_upto i + fizzbuzz_term i.
Proof.
  intros i Hi.
  unfold fizzbuzz_upto.
  assert (Hzi : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption).
  assert (Hzn : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; assumption).
  assert (Hif1 : (if (i + 1 <=? 0)%Z then 0 else fizzbuzz_upto_nat (Z.to_nat (i + 1))) =
                fizzbuzz_upto_nat (Z.to_nat (i + 1))).
  { destruct (i + 1 <=? 0)%Z eqn:He.
    - apply Z.leb_le in He. exfalso. lia.
    - reflexivity. }
  rewrite Hif1, Hzn. simpl. fold (Z.to_nat i). rewrite Hzi.
  destruct (i <=? 0)%Z eqn:Hile0.
  - apply Z.leb_le in Hile0.
    assert (Hi0 : i = 0) by lia. subst. simpl. reflexivity.
  - apply Z.leb_gt in Hile0. reflexivity.
Qed.

Lemma fizzbuzz_term_11 : forall i, Z.modulo i 11 = 0 -> fizzbuzz_term i = count_digit7 i.
Proof. intros i H. unfold fizzbuzz_term. rewrite (proj2 (Z.eqb_eq (Z.modulo i 11) 0) H). reflexivity. Qed.

Lemma fizzbuzz_term_13_not11 : forall i, Z.modulo i 11 <> 0 -> Z.modulo i 13 = 0 -> fizzbuzz_term i = count_digit7 i.
Proof.
  intros i H11 H13. unfold fizzbuzz_term.
  rewrite (proj2 (Z.eqb_neq (Z.modulo i 11) 0) H11).
  rewrite (proj2 (Z.eqb_eq (Z.modulo i 13) 0) H13). reflexivity.
Qed.

Lemma fizzbuzz_term_neither : forall i, Z.modulo i 11 <> 0 -> Z.modulo i 13 <> 0 -> fizzbuzz_term i = 0.
Proof.
  intros i H11 H13. unfold fizzbuzz_term.
  rewrite (proj2 (Z.eqb_neq (Z.modulo i 11) 0) H11).
  rewrite (proj2 (Z.eqb_neq (Z.modulo i 13) 0) H13). reflexivity.
Qed.

Lemma fizzbuzz_upto_nonneg : forall n, 0 <= fizzbuzz_upto n.
Proof.
  intros n. unfold fizzbuzz_upto.
  destruct (n <=? 0)%Z eqn:He.
  - lia.
  - assert (Hnn : forall m, 0 <= fizzbuzz_upto_nat m).
    { clear. induction m; simpl.
      - lia.
      - assert (0 <= fizzbuzz_term (Z.of_nat m)).
        { unfold fizzbuzz_term.
          destruct (Z.eqb (Z.modulo (Z.of_nat m) 11) 0); destruct (Z.eqb (Z.modulo (Z.of_nat m) 13) 0);
          pose proof (count_digit7_nonneg (Z.of_nat m)); lia. }
        lia. }
    apply Hnn.
Qed.
