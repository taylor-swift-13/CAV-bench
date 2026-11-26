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
From SimpleC.EE.CAV.verify_20260719_12122018311_p078_hex_key Require Import p078_hex_key_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p078_hex_key.
Local Open Scope sac.

(* Helper lemma: count_prime_hex_list distributes over append *)
Lemma count_prime_hex_list_app: forall l1 l2,
  count_prime_hex_list (l1 ++ l2) = count_prime_hex_list l1 + count_prime_hex_list l2.
Proof.
  induction l1; intros; simpl.
  - lia.
  - rewrite IHl1. lia.
Qed.

(* Helper lemma: count_prime_hex_list of a singleton *)
Lemma count_prime_hex_list_singleton: forall x,
  count_prime_hex_list (x :: nil) = (if is_prime_hex x then 1 else 0).
Proof.
  intros. simpl. lia.
Qed.

(* Helper lemma: firstn (S n) l = firstn n l ++ [nth n l d] when n < length l *)
Lemma firstn_S_nth: forall (A : Type) (l : list A) (n : nat) (d : A),
  (Nat.lt n (length l)) ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction l; intros n d Hlen; simpl in Hlen.
  - lia.
  - destruct n.
    + simpl. reflexivity.
    + simpl in *. apply Nat.succ_lt_mono in Hlen.
      rewrite IHl with (d := d) by lia.
      reflexivity.
Qed.

(* Helper lemma: relation between count_prime_hex_upto at i and i+1 *)
Lemma count_prime_hex_upto_S: forall i l,
  0 <= i -> i < Zlength l ->
  count_prime_hex_upto (i + 1) l =
  count_prime_hex_upto i l + (if is_prime_hex (Znth i l 0) then 1 else 0).
Proof.
  intros i l Hi_range Hi_len.
  unfold count_prime_hex_upto.
  assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. reflexivity. }
  rewrite Hnat.
  assert (Hlen_nat : Nat.lt (Z.to_nat i) (length l)).
  { rewrite Zlength_correct in Hi_len. lia. }
  rewrite (firstn_S_nth Z l (Z.to_nat i) 0 Hlen_nat).
  rewrite count_prime_hex_list_app.
  rewrite count_prime_hex_list_singleton.
  unfold Znth.
  reflexivity.
Qed.

(* Helper lemma: is_prime_hex computes correctly for each prime hex digit *)
Lemma is_prime_hex_68: is_prime_hex 68 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

Lemma is_prime_hex_66: is_prime_hex 66 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

Lemma is_prime_hex_55: is_prime_hex 55 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

Lemma is_prime_hex_53: is_prime_hex 53 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

Lemma is_prime_hex_51: is_prime_hex 51 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

Lemma is_prime_hex_50: is_prime_hex 50 = true.
Proof. unfold is_prime_hex. simpl. reflexivity. Qed.

(* Helper lemma: if a value is not any prime hex digit, is_prime_hex returns false *)
Lemma is_prime_hex_false: forall x,
  x <> 68 -> x <> 66 -> x <> 55 -> x <> 53 -> x <> 51 -> x <> 50 ->
  is_prime_hex x = false.
Proof.
  intros. unfold is_prime_hex.
  destruct (Z.eqb x 50) eqn:E50; simpl.
  { apply Z.eqb_eq in E50. contradiction. }
  destruct (Z.eqb x 51) eqn:E51; simpl.
  { apply Z.eqb_eq in E51. contradiction. }
  destruct (Z.eqb x 53) eqn:E53; simpl.
  { apply Z.eqb_eq in E53. contradiction. }
  destruct (Z.eqb x 55) eqn:E55; simpl.
  { apply Z.eqb_eq in E55. contradiction. }
  destruct (Z.eqb x 66) eqn:E66; simpl.
  { apply Z.eqb_eq in E66. contradiction. }
  destruct (Z.eqb x 68) eqn:E68; simpl.
  { apply Z.eqb_eq in E68. contradiction. }
  reflexivity.
Qed.

(* Helper: count_prime_hex_upto of Zlength l equals count_prime_hex_list l *)
Lemma count_prime_hex_upto_Zlength: forall l,
  count_prime_hex_upto (Zlength l) l = count_prime_hex_list l.
Proof.
  intros l. unfold count_prime_hex_upto.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  rewrite firstn_all.
  reflexivity.
Qed.

(* Helper: count_prime_hex_upto 0 l = 0 *)
Lemma count_prime_hex_upto_0: forall l,
  count_prime_hex_upto 0 l = 0.
Proof.
  intros l. unfold count_prime_hex_upto.
  rewrite Z2Nat.inj_0.
  cbv. reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  rewrite H.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial. symmetry. apply (count_prime_hex_upto_0 l).
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 68).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_68.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 55).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_55.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 51).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_51.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 50).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_50.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 53).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_53.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  assert (HZnth: Znth i l 0 = 66).
  { rewrite app_Znth1 in H by (try rewrite H8; lia). exact H. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      rewrite HZnth.
      rewrite is_prime_hex_66.
      lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      match goal with
      | H: out = count_prime_hex_upto i l |- _ => rewrite H
      end.
      rewrite (count_prime_hex_upto_S i l) by (try rewrite H8; lia).
      assert (His_prime: is_prime_hex (Znth i l 0) = false).
      { apply is_prime_hex_false; auto.
        - rewrite app_Znth1 in H by (try rewrite H8; lia). exact H.
        - rewrite app_Znth1 in H0 by (try rewrite H8; lia). exact H0.
        - rewrite app_Znth1 in H1 by (try rewrite H8; lia). exact H1.
        - rewrite app_Znth1 in H2 by (try rewrite H8; lia). exact H2.
        - rewrite app_Znth1 in H3 by (try rewrite H8; lia). exact H3.
        - rewrite app_Znth1 in H4 by (try rewrite H8; lia). exact H4. }
      rewrite His_prime.
      lia.
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. intros; auto.
    + dump_pre_spatial.
      assert (Hi_eq: i = len) by lia.
      subst i.
      match goal with
      | H: out = count_prime_hex_upto len l |- _ => rewrite H
      end.
      rewrite <- H2.
      apply count_prime_hex_upto_Zlength.
Qed.