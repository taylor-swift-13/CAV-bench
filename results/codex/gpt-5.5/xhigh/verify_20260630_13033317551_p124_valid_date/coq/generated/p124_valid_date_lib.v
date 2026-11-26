Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p124_valid_date.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list.

Lemma p124_digit_cases : forall z, is_digit z ->
  z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
  z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57.
Proof.
  unfold is_digit; intros; lia.
Qed.

Lemma p124_nat_of_digit_ascii_of_digit :
  forall z, is_digit z ->
    nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48)).
Proof.
  intros z Hz.
  pose proof (p124_digit_cases z Hz) as Hcases.
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H as [H | H]
  | H : ?x = _ |- _ => subst x
  end; vm_compute; reflexivity.
Qed.

Lemma p124_nat_of_2_digits_ascii_of_digits :
  forall z1 z2,
    is_digit z1 ->
    is_digit z2 ->
    nat_of_2_digits (ascii_of z1) (ascii_of z2) =
      Some (Z.to_nat ((z1 - 48) * 10 + (z2 - 48))).
Proof.
  intros z1 z2 Hz1 Hz2.
  unfold nat_of_2_digits.
  rewrite !p124_nat_of_digit_ascii_of_digit by assumption.
  f_equal.
  rewrite Z2Nat.inj_add by (unfold is_digit in *; lia).
  rewrite Z2Nat.inj_mul by (unfold is_digit in *; lia).
  replace (Z.to_nat 10) with 10%nat by reflexivity.
  lia.
Qed.

Lemma p124_nat_of_4_digits_ascii_of_digits :
  forall z1 z2 z3 z4,
    is_digit z1 ->
    is_digit z2 ->
    is_digit z3 ->
    is_digit z4 ->
    nat_of_4_digits (ascii_of z1) (ascii_of z2) (ascii_of z3) (ascii_of z4) =
      Some (Z.to_nat ((z1 - 48) * 1000 +
                      (z2 - 48) * 100 +
                      (z3 - 48) * 10 +
                      (z4 - 48))).
Proof.
  intros z1 z2 z3 z4 Hz1 Hz2 Hz3 Hz4.
  unfold nat_of_4_digits.
  rewrite !p124_nat_of_digit_ascii_of_digit by assumption.
  f_equal.
  repeat rewrite Z2Nat.inj_add by (unfold is_digit in *; lia).
  repeat rewrite Z2Nat.inj_mul by (unfold is_digit in *; lia).
  replace (Z.to_nat 1000) with 1000%nat by reflexivity.
  replace (Z.to_nat 100) with 100%nat by reflexivity.
  replace (Z.to_nat 10) with 10%nat by reflexivity.
  lia.
Qed.

Lemma p124_zlist_len10_decompose :
  forall l : list Z, Zlength l = 10 ->
  exists z0 z1 z2 z3 z4 z5 z6 z7 z8 z9,
    l = z0 :: z1 :: z2 :: z3 :: z4 :: z5 :: z6 :: z7 :: z8 :: z9 :: nil.
Proof.
  intros l Hlen.
  rewrite Zlength_correct in Hlen.
  destruct l as [| z0 l]; simpl in Hlen; try lia.
  destruct l as [| z1 l]; simpl in Hlen; try lia.
  destruct l as [| z2 l]; simpl in Hlen; try lia.
  destruct l as [| z3 l]; simpl in Hlen; try lia.
  destruct l as [| z4 l]; simpl in Hlen; try lia.
  destruct l as [| z5 l]; simpl in Hlen; try lia.
  destruct l as [| z6 l]; simpl in Hlen; try lia.
  destruct l as [| z7 l]; simpl in Hlen; try lia.
  destruct l as [| z8 l]; simpl in Hlen; try lia.
  destruct l as [| z9 l]; simpl in Hlen; try lia.
  destruct l as [| z10 l]; simpl in Hlen; try lia.
  exists z0, z1, z2, z3, z4, z5, z6, z7, z8, z9.
  reflexivity.
Qed.

Lemma p124_days_in_month_nat_Z :
  forall m, 1 <= m <= 12 ->
    days_in_month_nat (Z.to_nat m) = Z.to_nat (days_in_month m).
Proof.
  intros m Hm.
  assert (m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/
          m = 7 \/ m = 8 \/ m = 9 \/ m = 10 \/ m = 11 \/ m = 12) by lia.
  repeat match goal with
  | H : _ \/ _ |- _ => destruct H as [H | H]
  | H : ?x = _ |- _ => subst x
  end; vm_compute; reflexivity.
Qed.

Lemma p124_ascii_of_range_eq :
  forall z c,
    0 <= z < 256 ->
    ascii_of z = c ->
    z = Z.of_nat (nat_of_ascii c).
Proof.
  intros z c Hz Heq.
  unfold ascii_of in Heq.
  assert (Hlt : (Z.to_nat z < 256)%nat) by lia.
  apply f_equal with (f := nat_of_ascii) in Heq.
  rewrite nat_ascii_embedding in Heq by exact Hlt.
  rewrite <- Heq.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma p124_nat_of_digit_some_is_digit :
  forall z d,
    0 <= z < 256 ->
    nat_of_digit (ascii_of z) = Some d ->
    is_digit z.
Proof.
  intros z d Hz Hdigit.
  remember (ascii_of z) as c eqn:Hc.
  destruct c as [b0 b1 b2 b3 b4 b5 b6 b7].
  destruct b0; destruct b1; destruct b2; destruct b3;
    destruct b4; destruct b5; destruct b6; destruct b7;
    simpl in Hdigit; try discriminate.
  all: symmetry in Hc;
    apply p124_ascii_of_range_eq in Hc;
    [vm_compute in Hc; subst; unfold is_digit; lia | exact Hz].
Qed.

Lemma p124_problem_condition_implies_date_format :
  forall l,
    ascii_range l ->
    (match list_ascii_of_string (string_of_list l) with
     | [m1; m2; sep1; d1; d2; sep2; y1; y2; y3; y4] =>
         sep1 = "-"%char /\ sep2 = "-"%char /\
         (exists m d y,
            nat_of_2_digits m1 m2 = Some m /\
            nat_of_2_digits d1 d2 = Some d /\
            nat_of_4_digits y1 y2 y3 y4 = Some y /\
            (1 <= m <= 12)%nat /\
            (1 <= d <= days_in_month_nat m)%nat)
     | _ => False
     end) ->
    date_format l.
Proof.
  intros l Hascii Hcond.
  destruct l as [| z0 l]; simpl in Hcond; try contradiction.
  destruct l as [| z1 l]; simpl in Hcond; try contradiction.
  destruct l as [| z2 l]; simpl in Hcond; try contradiction.
  destruct l as [| z3 l]; simpl in Hcond; try contradiction.
  destruct l as [| z4 l]; simpl in Hcond; try contradiction.
  destruct l as [| z5 l]; simpl in Hcond; try contradiction.
  destruct l as [| z6 l]; simpl in Hcond; try contradiction.
  destruct l as [| z7 l]; simpl in Hcond; try contradiction.
  destruct l as [| z8 l]; simpl in Hcond; try contradiction.
  destruct l as [| z9 l]; simpl in Hcond; try contradiction.
  destruct l as [| z10 l]; simpl in Hcond; try contradiction.
  destruct Hcond as [Hsep2 [Hsep5 (m & d & y & Hm & Hd & Hy & _ & _)]].
  assert (Hz0 : 0 <= z0 < 256).
  { pose proof (Hascii 0 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z0 < 256) in Hrange; exact Hrange. }
  assert (Hz1 : 0 <= z1 < 256).
  { pose proof (Hascii 1 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z1 < 256) in Hrange; exact Hrange. }
  assert (Hz2 : 0 <= z2 < 256).
  { pose proof (Hascii 2 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z2 < 256) in Hrange; exact Hrange. }
  assert (Hz3 : 0 <= z3 < 256).
  { pose proof (Hascii 3 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z3 < 256) in Hrange; exact Hrange. }
  assert (Hz4 : 0 <= z4 < 256).
  { pose proof (Hascii 4 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z4 < 256) in Hrange; exact Hrange. }
  assert (Hz5 : 0 <= z5 < 256).
  { pose proof (Hascii 5 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z5 < 256) in Hrange; exact Hrange. }
  assert (Hz6 : 0 <= z6 < 256).
  { pose proof (Hascii 6 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z6 < 256) in Hrange; exact Hrange. }
  assert (Hz7 : 0 <= z7 < 256).
  { pose proof (Hascii 7 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z7 < 256) in Hrange; exact Hrange. }
  assert (Hz8 : 0 <= z8 < 256).
  { pose proof (Hascii 8 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z8 < 256) in Hrange; exact Hrange. }
  assert (Hz9 : 0 <= z9 < 256).
  { pose proof (Hascii 9 ltac:(rewrite !Zlength_cons, Zlength_nil; lia)) as Hrange.
    change (0 <= z9 < 256) in Hrange; exact Hrange. }
  assert (Hsep2Z : z2 = 45).
  { apply p124_ascii_of_range_eq in Hsep2; [vm_compute in Hsep2; exact Hsep2 | exact Hz2]. }
  assert (Hsep5Z : z5 = 45).
  { apply p124_ascii_of_range_eq in Hsep5; [vm_compute in Hsep5; exact Hsep5 | exact Hz5]. }
  unfold nat_of_2_digits in Hm.
  destruct (nat_of_digit (ascii_of z0)) eqn:Hz0d; try discriminate.
  destruct (nat_of_digit (ascii_of z1)) eqn:Hz1d; try discriminate.
  unfold nat_of_2_digits in Hd.
  destruct (nat_of_digit (ascii_of z3)) eqn:Hz3d; try discriminate.
  destruct (nat_of_digit (ascii_of z4)) eqn:Hz4d; try discriminate.
  unfold nat_of_4_digits in Hy.
  destruct (nat_of_digit (ascii_of z6)) eqn:Hz6d; try discriminate.
  destruct (nat_of_digit (ascii_of z7)) eqn:Hz7d; try discriminate.
  destruct (nat_of_digit (ascii_of z8)) eqn:Hz8d; try discriminate.
  destruct (nat_of_digit (ascii_of z9)) eqn:Hz9d; try discriminate.
  assert (Hd0Z : is_digit z0) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd1Z : is_digit z1) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd3Z : is_digit z3) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd4Z : is_digit z4) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd6Z : is_digit z6) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd7Z : is_digit z7) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd8Z : is_digit z8) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  assert (Hd9Z : is_digit z9) by (eapply p124_nat_of_digit_some_is_digit; eauto).
  unfold date_format.
  repeat split; try (rewrite !Zlength_cons, Zlength_nil; lia);
    try exact Hsep2Z;
    try exact Hsep5Z;
    try (change (Znth 0 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z0;
         unfold is_digit in Hd0Z; lia);
    try (change (Znth 1 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z1;
         unfold is_digit in Hd1Z; lia);
    try (change (Znth 3 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z3;
         unfold is_digit in Hd3Z; lia);
    try (change (Znth 4 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z4;
         unfold is_digit in Hd4Z; lia);
    try (change (Znth 6 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z6;
         unfold is_digit in Hd6Z; lia);
    try (change (Znth 7 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z7;
         unfold is_digit in Hd7Z; lia);
    try (change (Znth 8 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z8;
         unfold is_digit in Hd8Z; lia);
    try (change (Znth 9 [z0; z1; z2; z3; z4; z5; z6; z7; z8; z9] 0) with z9;
         unfold is_digit in Hd9Z; lia).
Qed.

Lemma p124_problem_spec_zero_from_not_date_format :
  forall l,
    ascii_range l ->
    (date_format l -> False) ->
    problem_124_spec l 0.
Proof.
  intros l Hascii Hnot.
  unfold problem_124_spec.
  split.
  - intro H; exfalso; lia.
  - intro Hcond.
    exfalso.
    apply Hnot.
    eapply p124_problem_condition_implies_date_format; eauto.
Qed.

Lemma p124_problem_spec_one_from_bounds :
  forall l mm dd,
    ascii_range l ->
    date_format l ->
    mm = month l ->
    dd = day l ->
    1 <= mm <= 12 ->
    1 <= dd <= days_in_month mm ->
    problem_124_spec l 1.
Proof.
  intros l mm dd Hascii Hfmt Hmm Hdd Hmm_range Hdd_range.
  unfold problem_124_spec.
  split; intro Htriv; [| reflexivity].
  destruct (p124_zlist_len10_decompose l) as
    (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & Hl).
  { unfold date_format in Hfmt; tauto. }
  subst l.
  simpl.
  unfold date_format in Hfmt.
  cbn in Hfmt.
  destruct Hfmt as
    [_ [Hsep2 [Hsep5 [Hd0 [Hd1 [Hd3 [Hd4 [Hd6 [Hd7 [Hd8 Hd9]]]]]]]]]].
  unfold month in Hmm; unfold day in Hdd; cbn in Hmm, Hdd.
  change (z2 = 45) in Hsep2.
  change (z5 = 45) in Hsep5.
  change (is_digit z0) in Hd0.
  change (is_digit z1) in Hd1.
  change (is_digit z3) in Hd3.
  change (is_digit z4) in Hd4.
  change (is_digit z6) in Hd6.
  change (is_digit z7) in Hd7.
  change (is_digit z8) in Hd8.
  change (is_digit z9) in Hd9.
  change (mm = (z0 - 48) * 10 + (z1 - 48)) in Hmm.
  change (dd = (z3 - 48) * 10 + (z4 - 48)) in Hdd.
  cbn.
  split.
  - rewrite Hsep2; vm_compute; reflexivity.
  - split.
    + rewrite Hsep5; vm_compute; reflexivity.
    + exists (Z.to_nat mm),
        (Z.to_nat dd),
        (Z.to_nat ((z6 - 48) * 1000 +
                   (z7 - 48) * 100 +
                   (z8 - 48) * 10 +
                   (z9 - 48))).
      repeat split.
      * change (nat_of_2_digits (ascii_of z0) (ascii_of z1) =
          Some (Z.to_nat mm)).
        rewrite p124_nat_of_2_digits_ascii_of_digits by assumption.
        rewrite Hmm; reflexivity.
      * change (nat_of_2_digits (ascii_of z3) (ascii_of z4) =
          Some (Z.to_nat dd)).
        rewrite p124_nat_of_2_digits_ascii_of_digits by assumption.
        rewrite Hdd; reflexivity.
      * change (nat_of_4_digits (ascii_of z6) (ascii_of z7) (ascii_of z8) (ascii_of z9) =
          Some (Z.to_nat ((z6 - 48) * 1000 +
                          (z7 - 48) * 100 +
                          (z8 - 48) * 10 +
                          (z9 - 48)))).
        rewrite p124_nat_of_4_digits_ascii_of_digits by assumption.
        reflexivity.
      * lia.
      * lia.
      * lia.
      * rewrite p124_days_in_month_nat_Z by lia.
        lia.
Qed.

Lemma p124_problem_spec_zero_from_invalid_bounds :
  forall l mm dd,
    ascii_range l ->
    date_format l ->
    mm = month l ->
    dd = day l ->
    (mm < 1 \/ mm > 12 \/ dd < 1 \/ dd > days_in_month mm) ->
    problem_124_spec l 0.
Proof.
  intros l mm dd Hascii Hfmt Hmm Hdd Hinvalid.
  unfold problem_124_spec.
  split.
  - intro H; exfalso; lia.
  - intro Hcond.
    exfalso.
    destruct (p124_zlist_len10_decompose l) as
      (z0 & z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & Hl).
    { unfold date_format in Hfmt; tauto. }
    subst l.
    simpl in Hcond.
    unfold date_format in Hfmt.
    cbn in Hfmt.
    destruct Hfmt as
      [_ [Hsep2 [Hsep5 [Hd0 [Hd1 [Hd3 [Hd4 [Hd6 [Hd7 [Hd8 Hd9]]]]]]]]]].
    unfold month in Hmm; unfold day in Hdd; cbn in Hmm, Hdd.
    change (is_digit z0) in Hd0.
    change (is_digit z1) in Hd1.
    change (is_digit z3) in Hd3.
    change (is_digit z4) in Hd4.
    change (is_digit z6) in Hd6.
    change (is_digit z7) in Hd7.
    change (is_digit z8) in Hd8.
    change (is_digit z9) in Hd9.
    change (mm = (z0 - 48) * 10 + (z1 - 48)) in Hmm.
    change (dd = (z3 - 48) * 10 + (z4 - 48)) in Hdd.
    destruct Hcond as
      [_ [_ (m & d & y & Hmparse & Hdparse & _ & Hmrange & Hdrange)]].
    rewrite p124_nat_of_2_digits_ascii_of_digits in Hmparse by assumption.
    rewrite p124_nat_of_2_digits_ascii_of_digits in Hdparse by assumption.
    rewrite <- Hmm in Hmparse.
    rewrite <- Hdd in Hdparse.
    inversion Hmparse; subst m; clear Hmparse.
    inversion Hdparse; subst d; clear Hdparse.
    destruct Hinvalid as [Hinvalid | [Hinvalid | [Hinvalid | Hinvalid]]].
    + lia.
    + lia.
    + lia.
    + rewrite p124_days_in_month_nat_Z in Hdrange by lia.
      lia.
Qed.
