(* ---------- Helper: flip_char corresponds to Upper/Lower on ascii ---------- *)

Local Close Scope string_scope.
Local Close Scope sac.

(* `flip_ascii` mirrors the spec's flip directly on Coq ascii. *)
Definition flip_ascii (c : ascii) : ascii :=
  if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
  then Upper c
  else if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
       then Lower c else c.

Local Close Scope Z_scope.

Lemma nat_of_ascii_upper_eq : forall c,
  nat_of_ascii (Upper c) =
    if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
    then (nat_of_ascii c - 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold Upper.
  destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hlow.
  - apply andb_prop in Hlow. destruct Hlow as [H1 H2].
    rewrite Nat.leb_le in H1, H2. simpl in H1, H2.
    simpl. rewrite nat_ascii_embedding.
    + reflexivity.
    + assert (Hlt : (nat_of_ascii c - 32 < 256)%nat).
      { apply (Nat.le_lt_trans _ 90 _).
        - replace (90%nat) with (122 - 32)%nat by reflexivity.
          apply Nat.sub_le_mono_r. exact H2.
        - auto with arith. }
      exact Hlt.
  - reflexivity.
Qed.

Lemma nat_of_ascii_lower_eq : forall c,
  nat_of_ascii (Lower c) =
    if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
    then (nat_of_ascii c + 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold Lower.
  destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hup.
  - apply andb_prop in Hup. destruct Hup as [H1 H2].
    rewrite Nat.leb_le in H1, H2. simpl in H1, H2.
    simpl. rewrite nat_ascii_embedding.
    + reflexivity.
    + assert (Hlt : (nat_of_ascii c + 32 < 256)%nat).
      { apply (Nat.le_lt_trans _ 122 _).
        - replace (122%nat) with (90 + 32)%nat by reflexivity.
          apply Nat.add_le_mono_r. exact H2.
        - auto with arith. }
      exact Hlt.
  - reflexivity.
Qed.

Lemma nat_of_ascii_flip_ascii : forall c,
  nat_of_ascii (flip_ascii c) =
    if (nat_of_ascii "a" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "z")%nat
    then (nat_of_ascii c - 32)%nat
    else if (nat_of_ascii "A" <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? nat_of_ascii "Z")%nat
         then (nat_of_ascii c + 32)%nat else nat_of_ascii c.
Proof.
  intros c. unfold flip_ascii.
  destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
            (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hlow.
  - rewrite nat_of_ascii_upper_eq. rewrite Hlow. reflexivity.
  - destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
              (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hup.
    + rewrite nat_of_ascii_lower_eq. rewrite Hup. reflexivity.
    + reflexivity.
Qed.

Local Open Scope Z_scope.

Lemma flip_char_range : forall z, 0 <= z <= 127 -> 0 <= flip_char z <= 127.
Proof.
  intros z Hz. unfold flip_char.
  destruct (Z.leb 97 z && Z.leb z 122) eqn:Hlow;
    destruct (Z.leb 65 z && Z.leb z 90) eqn:Hup; try lia.
  - apply andb_prop in Hlow. destruct Hlow. rewrite Z.leb_le in *. lia.
  - apply andb_prop in Hup. destruct Hup. rewrite Z.leb_le in *. lia.
Qed.

Lemma flip_ascii_char_bridge : forall z,
  0 <= z <= 127 ->
  flip_ascii (ascii_of z) = ascii_of (flip_char z).
Proof.
  intros z Hz.
  assert (Hn : nat_of_ascii (flip_ascii (ascii_of z)) = nat_of_ascii (ascii_of (flip_char z))).
  { rewrite nat_of_ascii_flip_ascii.
    rewrite nat_of_ascii_ascii_of_z by lia.
    rewrite nat_of_ascii_ascii_of_z by (apply flip_char_range; lia).
    unfold flip_char.
    destruct (Z.leb 97 z) eqn:H97; destruct (Z.leb z 122) eqn:H122;
      simpl; try rewrite Bool.andb_false_r; try rewrite Bool.andb_true_l;
    destruct (Z.leb 65 z) eqn:H65; destruct (Z.leb z 90) eqn:H90;
      simpl; try rewrite Bool.andb_false_l; try rewrite Bool.andb_true_l;
    try (rewrite Z2Nat.inj_sub by lia; reflexivity);
    try (rewrite Z2Nat.inj_add by lia; reflexivity);
    try reflexivity;
    try lia. }
  apply (f_equal ascii_of_nat) in Hn.
  rewrite !ascii_nat_embedding in Hn.
  exact Hn.
Qed.

(* ---------- Helper: problem_27_spec follows from pointwise flip_char ---------- *)

Lemma problem_27_spec_from_flip_char :
  forall (l out_l : list Z),
    Zlength l = Zlength out_l ->
    char_range l ->
    (forall i : Z, 0 <= i < Zlength l -> Znth i out_l 0 = flip_char (Znth i l 0)) ->
    problem_27_spec l out_l.
Proof.
  intros l out_l Hlen Hrange Hflip.
  unfold problem_27_spec.
  split.
  - rewrite !string_of_list_length.
    rewrite <- Hlen. reflexivity.
  - intros i c Hi Hget.
    assert (HiZ : Z.of_nat i < Zlength l).
    { rewrite <- string_of_list_length in Hi. rewrite Z2Nat.id by lia. lia. }
    assert (Hz : Znth (Z.of_nat i) l 0 = Z.of_nat (nat_of_ascii c)).
    { apply string_of_list_get_inv; auto. }
    rewrite <- Hz.
    rewrite (string_of_list_get out_l i) by (rewrite string_of_list_length; lia).
    rewrite Hflip by lia.
    rewrite flip_ascii_char_bridge by (apply Hrange; lia).
    destruct (IsLow c) eqn:Hlow; destruct (IsUp c) eqn:Hup.
    + (* impossible: both lower and upper *)
      unfold IsLow, IsUp in Hlow, Hup.
      destruct Hlow as [Hlow1 Hlow2]. destruct Hup as [Hup1 Hup2].
      exfalso. simpl in *. lia.
    + (* lower *)
      split; try tauto.
      unfold flip_ascii. rewrite Hlow. reflexivity.
    + (* upper *)
      split; try tauto.
      unfold flip_ascii. rewrite Hlow. rewrite Hup. reflexivity.
    + (* neither *)
      split; try tauto.
      unfold IsLow in Hlow. unfold IsUp in Hup.
      unfold flip_ascii.
      destruct ((nat_of_ascii "a" <=? nat_of_ascii c)%nat &&
                (nat_of_ascii c <=? nat_of_ascii "z")%nat) eqn:Hc1.
      * exfalso. apply andb_prop in Hc1. destruct Hc1.
        rewrite Nat.leb_le in *. simpl in *. tauto.
      * destruct ((nat_of_ascii "A" <=? nat_of_ascii c)%nat &&
                  (nat_of_ascii c <=? nat_of_ascii "Z")%nat) eqn:Hc2.
        -- exfalso. apply andb_prop in Hc2. destruct Hc2.
           rewrite Nat.leb_le in *. simpl in *. tauto.
        -- reflexivity.
Qed.

(* ---------- Helper: nonzero output follows from flip_char ---------- *)

Lemma flip_char_nonzero : forall z,
  0 <= z <= 127 -> z <> 0 -> flip_char z <> 0.
Proof.
  intros z Hz Hz0.
  unfold flip_char.
  destruct (Z.leb 97 z && Z.leb z 122) eqn:Hlow;
    destruct (Z.leb 65 z && Z.leb z 90) eqn:Hup.
  - apply andb_prop in Hlow, Hup. destruct Hlow as [H1 H2]. destruct Hup as [H3 H4].
    rewrite Z.leb_le in *. exfalso; lia.
  - apply andb_prop in Hlow. destruct Hlow. rewrite Z.leb_le in *. lia.
  - apply andb_prop in Hup. destruct Hup. rewrite Z.leb_le in *. lia.
  - lia.
Qed.

Local Open Scope string_scope.
Local Open Scope sac.
