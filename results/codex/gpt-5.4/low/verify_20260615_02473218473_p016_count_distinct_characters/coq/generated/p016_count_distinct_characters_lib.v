Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p016_count_distinct_characters.

Local Open Scope Z_scope.

Definition ascii_range (s : list Z) : Prop :=
  forall k, 0 <= k < Zlength s -> 0 <= Znth k s 0 <= 127.

Lemma add_unique_length_bound :
  forall x seen,
    (length (add_unique x seen) <= S (length seen))%nat.
Proof.
  intros x seen.
  unfold add_unique.
  destruct (mem_zb x seen); simpl; lia.
Qed.

Lemma collect_lower_length_bound :
  forall seen input,
    (length (collect_lower seen input) <= length seen + length input)%nat.
Proof.
  intros seen input.
  revert seen.
  induction input as [|x xs IH]; intros seen; simpl.
  - lia.
  - eapply Nat.le_trans.
    + apply IH.
    + pose proof (add_unique_length_bound (lower x) seen) as Hseen.
      apply Nat.add_le_mono_r with (p := length xs) in Hseen.
      replace (S (length seen) + length xs)%nat
        with (length seen + S (length xs))%nat in Hseen by lia.
      exact Hseen.
Qed.

Lemma Zlength_sublist0_le_local :
  forall hi (l : list Z),
    0 <= hi ->
    Zlength (sublist 0 hi l) <= hi.
Proof.
  intros hi l Hhi.
  rewrite Zlength_sublist'.
  simpl.
  destruct (le_dec (Z.to_nat hi) (length l)) as [Hle | Hgt].
  - rewrite Nat.min_l by lia.
    replace hi with (Z.of_nat (Z.to_nat hi)) by (apply Z2Nat.id; lia).
    lia.
  - rewrite Nat.min_r by lia.
    assert (Hlen : (length l <= Z.to_nat hi)%nat) by lia.
    apply Nat2Z.inj_le in Hlen.
    replace hi with (Z.of_nat (Z.to_nat hi)) by (apply Z2Nat.id; lia).
    lia.
Qed.

Lemma count_distinct_lower_upto_bound :
  forall i input,
    0 <= i ->
    0 <= count_distinct_lower_upto i input <= i.
Proof.
  intros i input Hi.
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  split.
  - apply Nat2Z.is_nonneg.
  - pose proof (collect_lower_length_bound nil (sublist 0 i input)) as Hlen.
    simpl in Hlen.
    apply Nat2Z.inj_le in Hlen.
    assert (Hsub : Z.of_nat (length (sublist 0 i input)) = Zlength (sublist 0 i input)).
    { symmetry. apply Zlength_correct. }
    rewrite Hsub in Hlen.
    eapply Z.le_trans; [exact Hlen|].
    apply Zlength_sublist0_le_local.
    lia.
Qed.
