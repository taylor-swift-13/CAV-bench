Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p106_f.

Local Open Scope Z_scope.

Lemma triangular_S (i : Z) :
  0 <= i -> triangular (i + 1) = triangular i + (i + 1).
Proof.
  intros Hi.
  unfold triangular.
  assert (Hn : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hn. simpl.
  assert (Hle : Z.leb (i + 1) 0 = false) by (apply Z.leb_gt; lia).
  rewrite Hle. simpl.
  replace (i + 1 - 1) with i by lia.
  reflexivity.
Qed.

Lemma factorial_S (i : Z) :
  0 <= i -> factorial (i + 1) = factorial i * (i + 1).
Proof.
  intros Hi.
  unfold factorial.
  assert (Hn : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hn. simpl.
  destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
  - subst. reflexivity.
  - assert (Hle : Z.leb (i + 1) 1 = false) by (apply Z.leb_gt; lia).
    rewrite Hle. simpl.
    replace (i + 1 - 1) with i by lia.
    rewrite Z.mul_comm. reflexivity.
Qed.

Lemma nth_map_in_range {A B : Type} (f : A -> B) (l : list A) (n : nat) (d1 : A) (d2 : B) :
  (n < length l)%nat -> nth n (map f l) d2 = f (nth n l d1).
Proof.
  revert n.
  induction l; intros n Hn; simpl in *; try lia.
  destruct n; simpl; auto.
  apply IHl. lia.
Qed.

Lemma f_seq_length (n : Z) :
  0 <= n -> Zlength (f_seq n) = n.
Proof.
  intros Hn.
  unfold f_seq.
  rewrite Zlength_correct, length_map, Zseq_length, Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma f_seq_Znth (n i : Z) :
  0 <= i < n -> Znth i (f_seq n) 0 = f_elem (i + 1).
Proof.
  intros [Hi Hn].
  unfold f_seq, Znth.
  rewrite nth_map_in_range with (d1 := 0).
  - f_equal. rewrite Zseq_nth by lia. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite Zseq_length. lia.
Qed.

Lemma f_seq_prefix (n i : Z) :
  0 <= i < n ->
  sublist 0 (i + 1) (f_seq n) = sublist 0 i (f_seq n) ++ f_elem (i + 1) :: nil.
Proof.
  intros Hrange.
  assert (Hlen : Zlength (f_seq n) = n) by (apply f_seq_length; lia).
  rewrite (sublist_split 0 (i + 1) i (f_seq n)) by lia.
  f_equal.
  rewrite (sublist_single 0 i (f_seq n)) by lia.
  rewrite f_seq_Znth by lia. reflexivity.
Qed.

Lemma f_seq_full_sublist (n : Z) :
  0 <= n -> sublist 0 n (f_seq n) = f_seq n.
Proof.
  intros Hn.
  rewrite (sublist_self (f_seq n) n) by (rewrite f_seq_length by lia; reflexivity).
  reflexivity.
Qed.

Lemma Zlength_sublist_f_seq (n i : Z) :
  0 <= i <= n -> Zlength (sublist 0 i (f_seq n)) = i.
Proof.
  intros [Hi Hin].
  rewrite Zlength_sublist0 by (rewrite f_seq_length by lia; lia).
  reflexivity.
Qed.

Lemma Zeven_iff_mod2 (i : Z) :
  Z.even i = true <-> i mod 2 = 0.
Proof.
  split.
  - intros Heven. rewrite Zmod_even. rewrite Heven. reflexivity.
  - intros Hmod. rewrite Zmod_even in Hmod. destruct (Z.even i); auto; discriminate.
Qed.

Lemma f_elem_even (i : Z) :
  Z.even i = true -> f_elem i = factorial i.
Proof.
  intros Heven. unfold f_elem. rewrite Heven. reflexivity.
Qed.

Lemma f_elem_odd (i : Z) :
  Z.even i = false -> f_elem i = triangular i.
Proof.
  intros Hodd. unfold f_elem. rewrite Hodd. reflexivity.
Qed.

Lemma Zeven_iff_rem2 (i : Z) :
  0 <= i -> Z.even i = true <-> Z.rem i 2 = 0.
Proof.
  intros Hi.
  rewrite Z.rem_mod_eq_0 by lia.
  apply Zeven_iff_mod2.
Qed.

Lemma f_elem_rem_even (i : Z) :
  0 <= i -> Z.rem i 2 = 0 -> f_elem i = factorial i.
Proof.
  intros Hi Hrem.
  rewrite f_elem_even by (rewrite Zeven_iff_rem2 by lia; assumption).
  reflexivity.
Qed.

Lemma f_elem_rem_odd (i : Z) :
  0 <= i -> Z.rem i 2 <> 0 -> f_elem i = triangular i.
Proof.
  intros Hi Hrem.
  destruct (Z.even i) eqn:Heven.
  - exfalso.
    pose proof (Zeven_iff_rem2 i Hi) as Hiff.
    rewrite Hiff in Heven.
    apply Hrem. assumption.
  - apply f_elem_odd. assumption.
Qed.
