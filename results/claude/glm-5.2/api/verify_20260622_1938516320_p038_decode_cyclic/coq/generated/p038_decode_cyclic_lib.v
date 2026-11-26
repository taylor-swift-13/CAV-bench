Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p038_decode_cyclic.
Import ListNotations.
Local Open Scope Z_scope.

Definition ascii_range (l : list Z) : Prop :=
  forall i, 0 <= i < Zlength l -> 0 <= Znth i l 0 < 256.

Lemma Znth_app_cons0 : forall (l: list Z) (n: Z),
  Znth n (app l (cons 0 nil)) 0 = Znth n l 0.
Proof.
  induction l; intros n.
  - rewrite app_nil_l. unfold Znth. destruct (Z.to_nat n) as [|n0].
    + reflexivity.
    + destruct n0; reflexivity.
  - destruct n.
    + unfold Znth. reflexivity.
    + assert (0 < Zpos p)%Z by lia.
      replace ((a :: l) ++ (cons 0 nil)) with (a :: (l ++ (cons 0 nil))) by reflexivity.
      rewrite !Znth_cons by lia.
      apply IHl.
    + unfold Znth. reflexivity.
Qed.

Lemma full_decode_len_nonneg : forall len, 0 <= len -> 0 <= full_decode_len len.
Proof.
  intros len Hlen. unfold full_decode_len.
  assert (H3 : (0 < 3)%Z) by lia.
  pose proof (Z.quot_pos len 3 Hlen H3) as Hdiv.
  assert (H3nn : 0 <= 3) by lia.
  apply Z.mul_nonneg_nonneg; [exact Hdiv | exact H3nn].
Qed.

Lemma full_decode_len_le : forall len, 0 <= len -> full_decode_len len <= len.
Proof.
  intros len Hlen. unfold full_decode_len.
  assert (H3 : (0 < 3)%Z) by lia.
  pose proof (Z.quot_rem' len 3) as Hdm.
  pose proof (Z.rem_bound_pos len 3 Hlen H3) as [Hmb1 Hmb2].
  set (q := len ÷ 3) in *.
  lia.
Qed.

Lemma decode_source_index_plus2 : forall len i,
  0 <= i -> (i + 1) mod 3 = 1 -> i < full_decode_len len ->
  decode_source_index len i = i + 2.
Proof.
  intros len i Hi Hmod Hlt.
  unfold decode_source_index.
  destruct (Z.ltb i (full_decode_len len)) eqn:E.
  - assert (Hrem : Z.rem (i + 1) 3 = 1).
    { assert (Hi1 : (0 <= i + 1)%Z) by lia.
      assert (H3 : (0 < 3)%Z) by lia.
      pose proof (Z.rem_mod_nonneg (i + 1) 3 Hi1 H3) as Heq.
      rewrite Heq. exact Hmod. }
    rewrite Hrem. reflexivity.
  - exfalso. apply Z.ltb_ge in E. lia.
Qed.

Lemma decode_source_index_minus1 : forall len i,
  0 <= i -> (i + 1) mod 3 <> 1 -> i < full_decode_len len ->
  decode_source_index len i = i - 1.
Proof.
  intros len i Hi Hmod Hlt.
  unfold decode_source_index.
  destruct (Z.ltb i (full_decode_len len)) eqn:E.
  - assert (Hrem : Z.rem (i + 1) 3 <> 1).
    { intro Hc. apply Hmod.
      assert (Hi1 : (0 <= i + 1)%Z) by lia.
      assert (H3 : (0 < 3)%Z) by lia.
      pose proof (Z.rem_mod_nonneg (i + 1) 3 Hi1 H3) as Heq.
      rewrite <- Heq. exact Hc. }
    destruct (Z.eqb (Z.rem (i + 1) 3) 1) eqn:Heq.
    + exfalso. apply Z.eqb_eq in Heq. contradiction.
    + reflexivity.
  - exfalso. apply Z.ltb_ge in E. lia.
Qed.

Lemma decode_source_index_id : forall len i,
  i >= full_decode_len len ->
  decode_source_index len i = i.
Proof.
  intros len i Hge.
  unfold decode_source_index.
  destruct (Z.ltb i (full_decode_len len)) eqn:E.
  - exfalso. apply Z.ltb_lt in E. lia.
  - reflexivity.
Qed.

Lemma bounds_i_plus_2 : forall len i,
  0 <= i -> 0 <= len -> (i + 1) mod 3 = 1 -> i < full_decode_len len ->
  i + 2 < len + 1.
Proof.
  intros len i Hi Hlen Hmod Hlt.
  unfold full_decode_len in *.
  assert (H3 : (0 < 3)%Z) by lia.
  assert (Hi1 : (0 <= i + 1)%Z) by lia.
  pose proof (Z.quot_rem' (i + 1) 3) as Hqr.
  pose proof (Z.rem_mod_nonneg (i + 1) 3 Hi1 H3) as Hrm.
  rewrite Hrm in Hqr.
  rewrite Hmod in Hqr.
  assert (Hq : i = 3 * ((i + 1) ÷ 3)) by lia.
  set (q := (i + 1) ÷ 3) in *.
  assert (Hqge : 0 <= q).
  { pose proof (Z.quot_pos (i + 1) 3 Hi1 H3) as Hqp. unfold q. exact Hqp. }
  assert (Hqlt : q < len ÷ 3).
  { assert (3 * q < (len ÷ 3) * 3) by (rewrite <- Hq; exact Hlt).
    nia. }
  assert (Hqle : q + 1 <= len ÷ 3) by lia.
  assert (H3q1 : 3 * (q + 1) <= (len ÷ 3) * 3) by nia.
  assert (H3le : (len ÷ 3) * 3 <= len).
  { pose proof (Z.quot_rem' len 3) as Hdm2.
    pose proof (Z.rem_bound_pos len 3 Hlen H3) as [Hr1 Hr2].
    set (q2 := len ÷ 3) in *. lia. }
  assert (3 * (q + 1) <= len) by lia.
  lia.
Qed.

Lemma bounds_i_minus_1 : forall len i,
  0 <= i -> (i + 1) mod 3 <> 1 -> i < full_decode_len len ->
  0 <= i - 1.
Proof.
  intros len i Hi Hmod Hlt.
  assert (i <> 0).
  { intro Hc. subst i. simpl in Hmod. unfold full_decode_len in Hlt.
    assert (1 mod 3 = 1)%Z by reflexivity. contradiction. }
  lia.
Qed.
