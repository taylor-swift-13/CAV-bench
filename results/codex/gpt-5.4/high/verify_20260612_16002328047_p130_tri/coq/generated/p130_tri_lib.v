Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p130_tri.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list.

Lemma tri_fuel_enough_nat :
  forall k fuel1 fuel2,
    (k <= fuel1)%nat ->
    (k <= fuel2)%nat ->
    tri_fuel fuel1 (Z.of_nat k) = tri_fuel fuel2 (Z.of_nat k).
Proof.
  induction k as [| [| k] IH]; intros fuel1 fuel2 Hfuel1 Hfuel2.
  - destruct fuel1, fuel2; reflexivity.
  - destruct fuel1 as [| fuel1]; [lia |].
    destruct fuel2 as [| fuel2]; [lia |].
    reflexivity.
  - destruct fuel1 as [| fuel1]; [lia |].
    destruct fuel1 as [| fuel1']; [lia |].
    destruct fuel2 as [| fuel2]; [lia |].
    destruct fuel2 as [| fuel2']; [lia |].
    simpl.
    remember (Z.of_nat (S (S k))) as i eqn:Hi.
    destruct (Z.eqb i 0) eqn:Hi0; [apply Z.eqb_eq in Hi0; lia |].
    destruct (Z.eqb i 1) eqn:Hi1; [apply Z.eqb_eq in Hi1; lia |].
    destruct (Z.eqb i 0) eqn:Hi0'; [apply Z.eqb_eq in Hi0'; lia |].
    destruct (Z.eqb i 1) eqn:Hi1'; [apply Z.eqb_eq in Hi1'; lia |].
    destruct (Z.even i) eqn:Heven; auto.
    f_equal.
    apply IH; lia.
Qed.

Lemma tri_fuel_enough :
  forall fuel i,
    0 <= i ->
    (Z.to_nat i <= fuel)%nat ->
    tri_fuel fuel i = tri i.
Proof.
  intros fuel i Hi Hfuel.
  replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
  unfold tri.
  apply tri_fuel_enough_nat; lia.
Qed.

Lemma tri_even_value :
  forall i,
    2 <= i ->
    Z.even i = true ->
    tri i = 1 + Z.quot i 2.
Proof.
  intros i Hi Heven.
  unfold tri.
  remember (Z.to_nat i) as k eqn:Hk.
  destruct k as [| [| k]]; [lia | lia |].
  simpl.
  destruct (Z.eqb i 0) eqn:Hi0; [apply Z.eqb_eq in Hi0; lia |].
  destruct (Z.eqb i 1) eqn:Hi1; [apply Z.eqb_eq in Hi1; lia |].
  rewrite Heven.
  reflexivity.
Qed.

Lemma tri_odd_value :
  forall i,
    2 <= i ->
    Z.even i = false ->
    tri i = (1 + Z.quot (i - 1) 2) + tri (i - 2) + (1 + Z.quot (i + 1) 2).
Proof.
  intros i Hi Hodd.
  unfold tri.
  remember (Z.to_nat i) as k eqn:Hk.
  destruct k as [| [| k]]; [lia | lia |].
  simpl.
  destruct (Z.eqb i 0) eqn:Hi0; [apply Z.eqb_eq in Hi0; lia |].
  destruct (Z.eqb i 1) eqn:Hi1; [apply Z.eqb_eq in Hi1; lia |].
  rewrite Hodd.
  f_equal.
  apply tri_fuel_enough.
  - lia.
  - replace (Z.to_nat (i - 2)) with k by lia.
    lia.
Qed.

Lemma tri_odd_value_code :
  forall i,
    2 <= i ->
    Z.even i = false ->
    tri i = tri (i - 1) + tri (i - 2) + 1 + Z.quot (i + 1) 2.
Proof.
  intros i Hi Hodd.
  rewrite tri_odd_value by assumption.
  rewrite (tri_even_value (i - 1)).
  - lia.
  - lia.
  - rewrite Z.even_pred.
    rewrite Zodd_even_bool.
    rewrite Hodd.
    reflexivity.
Qed.

Lemma tri_sequence_Zlength :
  forall n,
    0 <= n ->
    Zlength (tri_sequence n) = n + 1.
Proof.
  intros n Hn.
  unfold tri_sequence.
  rewrite Zlength_correct.
  rewrite map_length.
  rewrite Zseq_length.
  lia.
Qed.

Lemma tri_sequence_nth :
  forall n i,
    0 <= i <= n ->
    Znth i (tri_sequence n) 0 = tri i.
Proof.
  intros n i Hi.
  unfold Znth, tri_sequence.
  rewrite map_nth_len with (dy := 0).
  - rewrite Zseq_nth.
    + rewrite Z2Nat.id by lia.
      lia.
    + lia.
  - rewrite Zseq_length.
    lia.
Qed.

Lemma tri_sequence_prefix_two :
  forall n,
    1 <= n ->
    sublist 0 2 (tri_sequence n) = [1; 3].
Proof.
  intros n Hn.
  rewrite (sublist_split 0 2 1 (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (sublist_single 0 0 (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (sublist_single 0 1 (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (tri_sequence_nth n 0) by lia.
  rewrite (tri_sequence_nth n 1) by lia.
  unfold tri.
  reflexivity.
Qed.

Lemma tri_sequence_even_step :
  forall n i,
    2 <= i <= n ->
    Z.even i = true ->
    sublist 0 (i + 1) (tri_sequence n) =
    sublist 0 i (tri_sequence n) ++ [1 + Z.quot i 2].
Proof.
  intros n i Hi Heven.
  rewrite (sublist_split 0 (i + 1) i (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (sublist_single 0 i (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (tri_sequence_nth n i) by lia.
  rewrite tri_even_value by assumption.
  reflexivity.
Qed.

Lemma tri_sequence_odd_step :
  forall n i,
    2 <= i <= n ->
    Z.even i = false ->
    sublist 0 (i + 1) (tri_sequence n) =
    sublist 0 i (tri_sequence n) ++
      [Znth (i - 1) (sublist 0 i (tri_sequence n)) 0 +
       Znth (i - 2) (sublist 0 i (tri_sequence n)) 0 +
       1 + Z.quot (i + 1) 2].
Proof.
  intros n i Hi Hodd.
  rewrite (sublist_split 0 (i + 1) i (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (sublist_single 0 i (tri_sequence n)).
  2: { rewrite tri_sequence_Zlength by lia. lia. }
  rewrite (tri_sequence_nth n i) by lia.
  rewrite tri_odd_value_code by assumption.
  rewrite (Znth_sublist_lt 0 i (tri_sequence n) (i - 1)) by (rewrite tri_sequence_Zlength by lia; lia).
  rewrite (Znth_sublist_lt 0 i (tri_sequence n) (i - 2)) by (rewrite tri_sequence_Zlength by lia; lia).
  rewrite (tri_sequence_nth n (i - 1)) by lia.
  rewrite (tri_sequence_nth n (i - 2)) by lia.
  reflexivity.
Qed.
