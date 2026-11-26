Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope Z_scope.

Lemma match_at_zb_out_of_range (i : Z) (input substring : list Z) :
  i + Zlength substring > Zlength input ->
  match_at_zb i input substring = false.
Proof.
  intros Hgt.
  unfold match_at_zb.
  destruct (Z.ltb 0 (Zlength substring)) eqn:Hlt; simpl; auto.
  destruct (Z.leb (i + Zlength substring) (Zlength input)) eqn:Hle; simpl; auto.
  apply Z.leb_le in Hle. lia.
Qed.

Lemma count_matches_upto_zero_sub (input : list Z) (n : Z) :
  count_matches_upto n input nil = 0.
Proof.
  unfold count_matches_upto.
  induction (Z.to_nat n); simpl; auto.
  rewrite IHn0.
  unfold match_at_zb.
  simpl. reflexivity.
Qed.

Lemma count_matches_upto_zero_input (substring : list Z) (n : Z) :
  n <= 0 ->
  count_matches_upto n nil substring = 0.
Proof.
  intros Hle.
  unfold count_matches_upto.
  assert (Z.to_nat n = 0%nat) as ->.
  { destruct n; simpl; auto; lia. }
  reflexivity.
Qed.

Lemma count_matches_upto_gt (input substring : list Z) (n : Z) :
  Zlength substring > Zlength input ->
  count_matches_upto n input substring = 0.
Proof.
  intros Hgt.
  unfold count_matches_upto.
  induction (Z.to_nat n); simpl; auto.
  rewrite IHn0.
  assert (Hmatch : match_at_zb (Z.of_nat n0) input substring = false).
  { apply match_at_zb_out_of_range. lia. }
  rewrite Hmatch. lia.
Qed.

Lemma count_matches_upto_nat_extend (input substring : list Z) (k : nat) :
  (forall i : Z, Z.of_nat k <= i < Z.of_nat k + Zlength substring ->
    match_at_zb i input substring = false) ->
  forall fuel : nat,
  Z.of_nat fuel <= Zlength substring ->
  count_matches_upto_nat (k + fuel) input substring =
  count_matches_upto_nat k input substring.
Proof.
  intros Hfalse.
  induction fuel as [| fuel IH].
  - rewrite Nat.add_0_r. reflexivity.
  - intros Hbound.
    rewrite Nat.add_succ_r.
    simpl.
    rewrite Nat2Z.inj_succ in Hbound.
    assert (IHbound : Z.of_nat fuel <= Zlength substring) by lia.
    specialize (IH IHbound).
    rewrite IH.
    assert (Hmatch : match_at_zb (Z.of_nat (k + fuel)) input substring = false).
    { apply Hfalse. split; lia. }
    rewrite Hmatch.
    lia.
Qed.

Lemma count_matches_upto_Zlength (input substring : list Z) (n m : Z) :
  Zlength input = n ->
  Zlength substring = m ->
  0 < m <= n ->
  count_matches_upto (n - m + 1) input substring =
  count_matches_upto n input substring.
Proof.
  intros Hlen Hlen_sub Hrange.
  unfold count_matches_upto.
  assert (Hnpos : 0 <= n) by lia.
  assert (Hmpos : 0 < m) by lia.
  assert (Z.to_nat n = Z.to_nat (n - m + 1) + Z.to_nat (m - 1))%nat as Hsplit.
  {
    rewrite <- (Z2Nat.id (n - m + 1)) by lia.
    rewrite <- (Z2Nat.id (m - 1)) by lia.
    rewrite <- Z2Nat.inj_add; try lia.
    f_equal. lia.
  }
  rewrite Hsplit.
  apply count_matches_upto_nat_extend.
  - intros i Hi_range.
    apply match_at_zb_out_of_range.
    rewrite Hlen, Hlen_sub.
    assert (Z.of_nat (Z.to_nat (n - m + 1)) = n - m + 1) as Hk_eq.
    { rewrite Z2Nat.id; lia. }
    rewrite Hk_eq in Hi_range.
    lia.
  - rewrite Z2Nat.id; lia.
Qed.
