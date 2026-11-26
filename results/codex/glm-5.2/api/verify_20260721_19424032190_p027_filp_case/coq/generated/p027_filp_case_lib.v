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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p027_filp_case.
Local Open Scope sac.

Lemma nat_of_ascii_of_z : forall z, 0 <= z < 256 -> nat_of_ascii (ascii_of z) = Z.to_nat z.
Proof. intros z Hz. unfold ascii_of. apply nat_ascii_embedding. lia. Qed.

Lemma string_of_list_length_nat : forall (l : list Z),
  (String.length (string_of_list l) = length l)%nat.
Proof.
  induction l as [|x xs IH]; simpl. reflexivity. rewrite IH. reflexivity.
Qed.

Lemma string_of_list_get_eq : forall (l : list Z) (i : nat),
  (i < String.length (string_of_list l))%nat ->
  String.get i (string_of_list l) = Some (ascii_of (Znth (Z.of_nat i) l 0%Z)).
Proof.
  induction l as [|x xs IH]; intros i Hi.
  - simpl in Hi. inversion Hi.
  - destruct i as [|n].
    + simpl. apply f_equal. unfold Znth. simpl. reflexivity.
    + change (String.get (S n) (String (ascii_of x) (string_of_list xs))) with (String.get n (string_of_list xs)).
      replace (Znth (Z.of_nat (S n)) (x :: xs) 0) with (Znth (Z.of_nat n) xs 0).
      2: { unfold Znth. rewrite !Nat2Z.id. simpl. reflexivity. }
      apply IH. simpl in Hi. lia.
Qed.

Lemma string_of_list_map_get_eq : forall (l : list Z) (i : nat),
  (i < String.length (string_of_list l))%nat ->
  String.get i (string_of_list (map flip_char l)) = Some (ascii_of (flip_char (Znth (Z.of_nat i) l 0%Z))).
Proof.
  induction l as [|x xs IH]; intros i Hi.
  - simpl in Hi. inversion Hi.
  - destruct i as [|n].
    + simpl. apply f_equal. unfold Znth. simpl. reflexivity.
    + change (String.get (S n) (String (ascii_of (flip_char x)) (string_of_list (map flip_char xs)))) with (String.get n (string_of_list (map flip_char xs))).
      replace (Znth (Z.of_nat (S n)) (x :: xs) 0) with (Znth (Z.of_nat n) xs 0).
      2: { unfold Znth. rewrite !Nat2Z.id. simpl. reflexivity. }
      apply IH. simpl in Hi. lia.
Qed.

Lemma string_of_list_map_length_eq : forall (l : list Z),
  String.length (string_of_list (map flip_char l)) = String.length (string_of_list l).
Proof.
  induction l as [|x xs IH]; simpl; f_equal; [reflexivity | exact IH].
Qed.

Lemma signed_last_nbits_eq_8 : forall x, 0 <= x <= 127 -> signed_last_nbits x 8 = x.
Proof.
  intros x Hx. unfold signed_last_nbits.
  assert (H256 : 2 ^ 8 = 256) by reflexivity.
  assert (H128 : 2 ^ (8 - 1) = 128) by reflexivity.
  rewrite H256.
  rewrite Zmod_small by lia.
  rewrite H128.
  destruct (Coqlib.zlt x 128). reflexivity. lia.
Qed.

Lemma flip_char_nonzero : forall x, 0 <= x <= 127 -> x <> 0 -> flip_char x <> 0.
Proof.
  intros x Hx Hne. unfold flip_char.
  destruct (Z.leb 97 x) eqn:E1.
  - destruct (Z.leb x 122) eqn:E2.
    + simpl. apply Z.leb_le in E1, E2. lia.
    + simpl. destruct (Z.leb 65 x) eqn:E3.
      * destruct (Z.leb x 90) eqn:E4. simpl. lia. simpl. exact Hne.
      * simpl. exact Hne.
  - simpl. destruct (Z.leb 65 x) eqn:E3.
    + destruct (Z.leb x 90) eqn:E4. simpl. apply Z.leb_le in E3, E4. lia. simpl. exact Hne.
    + simpl. exact Hne.
Qed.

Lemma Znth_map : forall {A B : Type} (f : A -> B) (i : Z) (l : list A) (d : B) (d' : A),
  0 <= i < Zlength l -> Znth i (map f l) d = f (Znth i l d').
Proof.
  intros A B f i l d d' Hi. unfold Znth.
  assert (Hinbounds : (Z.to_nat i < length (map f l))%nat).
  { rewrite length_map. rewrite Zlength_correct in Hi.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
  rewrite (@nth_indep B (map f l) (Z.to_nat i) d (f d') Hinbounds).
  rewrite map_nth. reflexivity.
Qed.

Lemma problem_27_spec_flip : forall l, char_range l -> problem_27_spec l (map flip_char l).
Proof.
  intros l Hcr. unfold problem_27_spec. split.
  - rewrite string_of_list_map_length_eq. reflexivity.
  - intros i c Hi Hget.
    assert (Hz : 0 <= Znth (Z.of_nat i) l 0 <= 127).
    { apply Hcr. rewrite Zlength_correct. split.
      - apply Nat2Z.is_nonneg.
      - apply Nat2Z.inj_lt.
        pose proof Hi as Hi'. rewrite string_of_list_length_nat in Hi'. exact Hi'. }
    assert (Hna : nat_of_ascii (ascii_of (Znth (Z.of_nat i) l 0%Z)) = Z.to_nat (Znth (Z.of_nat i) l 0%Z))
      by (apply nat_of_ascii_of_z; lia).
    rewrite (string_of_list_get_eq l i) in Hget.
    2: { exact Hi. }
    injection Hget as Hc. subst c.
    assert (Hget2 : String.get i (string_of_list (map flip_char l)) = Some (ascii_of (flip_char (Znth (Z.of_nat i) l 0%Z)))).
    { apply string_of_list_map_get_eq. exact Hi. }
    rewrite Hget2.
    split.
    + intros HIsLow. unfold IsLow in HIsLow. rewrite Hna in HIsLow.
      pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid.
      assert (H97 : 97 <= Znth (Z.of_nat i) l 0%Z).
      { assert (Hlo := proj1 HIsLow).
        replace (nat_of_ascii "a")%nat with 97%nat in Hlo by reflexivity.
        apply Nat2Z.inj_le in Hlo. rewrite <- Hid. lia. }
      assert (H122 : Znth (Z.of_nat i) l 0 <= 122).
      { assert (Hhi := proj2 HIsLow).
        replace (nat_of_ascii "z")%nat with 122%nat in Hhi by reflexivity.
        apply Nat2Z.inj_le in Hhi. rewrite <- Hid. lia. }
      unfold flip_char.
      assert (E1 : Z.leb 97 (Znth (Z.of_nat i) l 0%Z) = true) by (apply Z.leb_le; lia).
      assert (E2 : Z.leb (Znth (Z.of_nat i) l 0%Z) 122 = true) by (apply Z.leb_le; lia).
      rewrite E1, E2, andb_true_r. simpl.
      unfold Upper. rewrite Hna.
      assert (NE1 : (97 <=? Z.to_nat (Znth (Z.of_nat i) l 0%Z))%nat = true).
      { apply Nat.leb_le. apply Nat2Z.inj_le. rewrite Hid. lia. }
      assert (NE2 : (Z.to_nat (Znth (Z.of_nat i) l 0%Z) <=? 122)%nat = true).
      { apply Nat.leb_le. apply Nat2Z.inj_le. rewrite Hid. lia. }
      replace (nat_of_ascii "a")%nat with 97%nat by reflexivity.
      replace (nat_of_ascii "z")%nat with 122%nat by reflexivity.
      rewrite NE1, NE2, andb_true_r. simpl.
      unfold ascii_of. f_equal.
      destruct (Z.to_nat (Znth (Z.of_nat i) l 0%Z)) as [|n] eqn:En.
      * pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2. rewrite En in Hid2. simpl in Hid2. lia.
      * assert (Ez : Znth (Z.of_nat i) l 0 = Z.of_nat (S n)).
        { pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2. rewrite En in Hid2. lia. }
        rewrite Ez.
        assert (H32 : 32 = Z.of_nat 32%nat) by reflexivity.
        rewrite H32. rewrite <- Nat2Z.inj_sub.
        2: { assert (Hsn : (97 <= S n)%nat) by (apply Nat2Z.inj_le; rewrite <- Ez; lia). lia. }
        rewrite !Nat2Z.id. reflexivity.
    + split.
      * intros HIsUp. unfold IsUp in HIsUp. rewrite Hna in HIsUp.
        pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid.
        assert (H65 : 65 <= Znth (Z.of_nat i) l 0%Z).
        { assert (Hlo := proj1 HIsUp).
          replace (nat_of_ascii "A")%nat with 65%nat in Hlo by reflexivity.
          apply Nat2Z.inj_le in Hlo. rewrite <- Hid. lia. }
        assert (H90 : Znth (Z.of_nat i) l 0 <= 90).
        { assert (Hhi := proj2 HIsUp).
          replace (nat_of_ascii "Z")%nat with 90%nat in Hhi by reflexivity.
          apply Nat2Z.inj_le in Hhi. rewrite <- Hid. lia. }
        unfold flip_char.
        assert (NE1 : Z.leb 97 (Znth (Z.of_nat i) l 0%Z) = false) by (apply Z.leb_gt; lia).
        rewrite NE1. simpl.
        assert (E3 : Z.leb 65 (Znth (Z.of_nat i) l 0%Z) = true) by (apply Z.leb_le; lia).
        assert (E4 : Z.leb (Znth (Z.of_nat i) l 0%Z) 90 = true) by (apply Z.leb_le; lia).
        rewrite E3, E4, andb_true_r. simpl.
        unfold Lower. rewrite Hna.
        assert (NE3 : (65 <=? Z.to_nat (Znth (Z.of_nat i) l 0%Z))%nat = true).
        { apply Nat.leb_le. apply Nat2Z.inj_le. rewrite Hid. lia. }
        assert (NE4 : (Z.to_nat (Znth (Z.of_nat i) l 0%Z) <=? 90)%nat = true).
        { apply Nat.leb_le. apply Nat2Z.inj_le. rewrite Hid. lia. }
        replace (nat_of_ascii "A")%nat with 65%nat by reflexivity.
        replace (nat_of_ascii "Z")%nat with 90%nat by reflexivity.
        rewrite NE3, NE4, andb_true_r. simpl.
        unfold ascii_of. f_equal.
        destruct (Z.to_nat (Znth (Z.of_nat i) l 0%Z)) as [|n] eqn:En.
        ** pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2. rewrite En in Hid2. simpl in Hid2. lia.
        ** assert (Ez : Znth (Z.of_nat i) l 0 = Z.of_nat (S n)).
           { pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2. rewrite En in Hid2. lia. }
           rewrite Ez.
           assert (H32 : 32 = Z.of_nat 32%nat) by reflexivity.
           rewrite H32. rewrite <- Nat2Z.inj_add.
           rewrite !Nat2Z.id. reflexivity.
      * intros [HnL HnU].
        assert (HnLow : ~ (97 <= Znth (Z.of_nat i) l 0%Z <= 122)).
        { intro Hc. apply HnL. unfold IsLow. rewrite Hna.
          replace (nat_of_ascii "a")%nat with 97%nat by reflexivity.
          replace (nat_of_ascii "z")%nat with 122%nat by reflexivity.
          pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2.
          lia. }
        assert (HnUp : ~ (65 <= Znth (Z.of_nat i) l 0%Z <= 90)).
        { intro Hc. apply HnU. unfold IsUp. rewrite Hna.
          replace (nat_of_ascii "A")%nat with 65%nat by reflexivity.
          replace (nat_of_ascii "Z")%nat with 90%nat by reflexivity.
          pose proof (Z2Nat.id (Znth (Z.of_nat i) l 0%Z) (proj1 Hz)) as Hid2.
          lia. }
        unfold flip_char.
        destruct (Z.leb 97 (Znth (Z.of_nat i) l 0%Z)) eqn:E1; simpl.
        { destruct (Z.leb (Znth (Z.of_nat i) l 0%Z) 122) eqn:E1b; simpl.
          { apply Z.leb_le in E1, E1b. exfalso. apply HnLow. lia. }
          { destruct (Z.leb 65 (Znth (Z.of_nat i) l 0%Z)) eqn:E2; simpl.
            { destruct (Z.leb (Znth (Z.of_nat i) l 0%Z) 90) eqn:E3; simpl.
              { apply Z.leb_le in E2, E3. exfalso. apply HnUp. lia. }
              { reflexivity. } }
            { reflexivity. } } }
        { destruct (Z.leb 65 (Znth (Z.of_nat i) l 0%Z)) eqn:E2; simpl.
          { destruct (Z.leb (Znth (Z.of_nat i) l 0%Z) 90) eqn:E3; simpl.
            { apply Z.leb_le in E2, E3. exfalso. apply HnUp. lia. }
            { reflexivity. } }
          { reflexivity. } }
Qed.
