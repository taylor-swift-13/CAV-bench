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
From SimpleC.EE.CAV.verify_20260623_13030715096_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Import ListNotations.

(* ========== Helper lemmas about count_regular_vowels ========== *)

Lemma firstn_S_split : forall (l : list Z) n,
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ [nth n l 0].
Proof.
  induction l as [| a l IH]; intros n Hlt; simpl in *.
  - lia.
  - destruct n as [| n']; simpl.
    + reflexivity.
    + f_equal. apply IH. lia.
Qed.

Lemma count_app_single : forall l x,
  count_regular_vowels_list (l ++ [x]) =
  count_regular_vowels_list l + (if is_regular_vowel x then 1 else 0).
Proof.
  induction l as [| a l IH]; intros x; simpl.
  - destruct (is_regular_vowel x); lia.
  - rewrite IH. destruct (is_regular_vowel a); lia.
Qed.

Lemma count_upto_0 : forall l,
  count_regular_vowels_upto 0 l = 0.
Proof.
  intros. unfold count_regular_vowels_upto. simpl. reflexivity.
Qed.

Lemma count_upto_step : forall i l,
  0 <= i < Zlength l ->
  count_regular_vowels_upto (i + 1) l =
  count_regular_vowels_upto i l +
  (if is_regular_vowel (Znth i l 0) then 1 else 0).
Proof.
  intros i l [Hi Hilt]. unfold count_regular_vowels_upto, Znth.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by
    (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  rewrite firstn_S_split.
  - rewrite count_app_single. reflexivity.
  - rewrite Zlength_correct in Hilt.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma count_upto_full : forall l,
  count_regular_vowels_upto (Zlength l) l = count_regular_vowels_list l.
Proof.
  intros. unfold count_regular_vowels_upto.
  rewrite Zlength_correct, Nat2Z.id.
  rewrite firstn_all. reflexivity.
Qed.

Lemma count_upto_bound : forall i l,
  0 <= i <= Zlength l ->
  0 <= count_regular_vowels_upto i l <= i.
Proof.
  intros i l [Hi Hile]. unfold count_regular_vowels_upto.
  rewrite Zlength_correct in Hile.
  remember (Z.to_nat i) as n eqn:Hneq.
  assert (Hni : Z.of_nat n = i) by (subst n; rewrite Z2Nat.id; lia).
  rewrite <- Hni.
  assert (Hnl : (n <= length l)%nat) by (subst n; apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia).
  clear Hi Hile Hni Hneq i.
  revert n Hnl.
  induction l as [| a l IH]; intros n Hnl.
  - destruct n; simpl in *; try lia.
  - destruct n as [| n']; simpl.
    + lia.
    + simpl in Hnl. assert (Hn'l : (n' <= length l)%nat) by lia.
      specialize (IH n' Hn'l).
      replace (Z.of_nat (S n')) with (Z.of_nat n' + 1) by lia.
      destruct (is_regular_vowel a); lia.
Qed.

Lemma Znth_app_l : forall l (x : Z) i d,
  0 <= i < Zlength l -> Znth i (l ++ [x]) d = Znth i l d.
Proof.
  intros l x i d Hi. apply (app_Znth1 d).
  exact Hi.
Qed.

Lemma is_regular_vowel_decompose : forall x,
  is_regular_vowel x = true <->
  x = 97 \/ x = 101 \/ x = 105 \/ x = 111 \/ x = 117 \/
  x = 65 \/ x = 69 \/ x = 73 \/ x = 79 \/ x = 85.
Proof.
  intros. unfold is_regular_vowel.
  rewrite !orb_true_iff, !Z.eqb_eq. tauto.
Qed.

Lemma is_regular_vowel_neg : forall x,
  x <> 97 -> x <> 101 -> x <> 105 -> x <> 111 -> x <> 117 ->
  x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
  is_regular_vowel x = false.
Proof.
  intros. unfold is_regular_vowel.
  repeat (rewrite orb_false_iff; split); apply Z.eqb_neq; assumption.
Qed.

(* ========== Now the actual proofs ========== *)

Lemma safety_count_plus_one_bound : forall (len count i : Z) (l : list Z),
  0 <= len -> len < INT_MAX -> Zlength l = len -> 0 <= i -> i <= len ->
  i < len ->
  count = count_regular_vowels_upto i l ->
  count + 1 <= INT_MAX /\ INT_MIN <= count + 1.
Proof.
  intros.
  pose proof count_upto_bound i l ltac:(lia).
  lia.
Qed.

Lemma safety_count_plus_one_bound_le : forall (len count i : Z) (l : list Z),
  0 <= len -> len < INT_MAX -> Zlength l = len -> 0 <= i -> i <= len ->
  count = count_regular_vowels_upto i l ->
  count + 1 <= INT_MAX /\ INT_MIN <= count + 1.
Proof.
  intros.
  pose proof count_upto_bound i l ltac:(lia).
  lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof. pre_process. entailer!.
  all: (pose proof count_upto_bound i l ltac:(lia); lia). Qed.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process. subst. entailer!.
Qed.

(* The "vowel" cases 2_1..2_10: count + 1 = count_regular_vowels_upto (i+1) l *)
Ltac solve_entail_vowel_case :=
  pre_process; entailer!;
  match goal with
  | [ Hi : ?i < ?len, Hlen : Zlength ?l = ?len, Hcount : ?count = count_regular_vowels_upto ?i ?l, H : Znth ?i (?l ++ _) 0 = _ |- _ ] =>
      let Hidx := fresh "Hidx" in
      assert (Hidx : 0 <= i < Zlength l) by lia;
      rewrite (Znth_app_l l 0 i 0 Hidx) in H;
      rewrite count_upto_step by lia;
      unfold is_regular_vowel; rewrite H; simpl; lia
  end.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof. solve_entail_vowel_case. Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process. entailer!.
  match goal with
  | [ H : Znth ?i (?l ++ _) 0 <> 97 |- _ ] =>
      assert (Hidx : 0 <= i < Zlength l) by lia;
      rewrite (Znth_app_l l 0 i 0 Hidx) in *
  end.
  rewrite count_upto_step by lia.
  match goal with
  | [ H : Znth _ _ _ <> 97 |- _ ] =>
      rewrite is_regular_vowel_neg by assumption
  end. lia.
Qed.

(* return_wit_1: last char = 121 (y), count + 1 should equal count_list + last_y_add *)
(* Helper: for last char *)
Lemma return_helper_y : forall (l : list Z) (count : Z),
  Zlength l > 0 ->
  Znth (Zlength l - 1) l 0 = 121 \/ Znth (Zlength l - 1) l 0 = 89 ->
  count = count_regular_vowels_list l ->
  problem_64_spec l (count + 1).
Proof.
  intros l count Hlen Hor Hc.
  unfold problem_64_spec, last_y_add.
  destruct (Z.eqb (Zlength l) 0) eqn:Hz.
  - apply Z.eqb_eq in Hz. lia.
  - unfold is_y.
    destruct Hor as [Hy | HY].
    + rewrite Hy. simpl. lia.
    + rewrite HY. simpl. lia.
Qed.

Lemma return_helper_other : forall (l : list Z) (count : Z),
  Zlength l > 0 ->
  Znth (Zlength l - 1) l 0 <> 121 ->
  Znth (Zlength l - 1) l 0 <> 89 ->
  count = count_regular_vowels_list l ->
  problem_64_spec l count.
Proof.
  intros l count Hlen Hy HY Hc.
  unfold problem_64_spec, last_y_add.
  destruct (Z.eqb (Zlength l) 0) eqn:Hz.
  - apply Z.eqb_eq in Hz. lia.
  - unfold is_y.
    assert (E1 : Z.eqb (Znth (Zlength l - 1) l 0) 121 = false) by (apply Z.eqb_neq; auto).
    assert (E2 : Z.eqb (Znth (Zlength l - 1) l 0) 89 = false) by (apply Z.eqb_neq; auto).
    rewrite E1, E2. simpl. lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process. entailer!.
  match goal with
  | [ H4 : Zlength l = len |- _ ] => rewrite <- H4 in *
  end.
  match goal with
  | [ Hi : i >= Zlength l, Hi2 : i <= Zlength l |- _ ] =>
      assert (Hieq : i = Zlength l) by lia; rewrite Hieq in *
  end.
  rewrite count_upto_full in *.
  apply return_helper_y; try lia.
  left.
  assert (HZ : 0 <= Zlength l - 1 < Zlength l) by lia.
  rewrite (Znth_app_l l 0 (Zlength l - 1) 0 HZ) in *.
  assumption.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process. entailer!.
  match goal with
  | [ H4 : Zlength l = len |- _ ] => rewrite <- H4 in *
  end.
  match goal with
  | [ Hi : i >= Zlength l, Hi2 : i <= Zlength l |- _ ] =>
      assert (Hieq : i = Zlength l) by lia; rewrite Hieq in *
  end.
  rewrite count_upto_full in *.
  apply return_helper_y; try lia.
  right.
  assert (HZ : 0 <= Zlength l - 1 < Zlength l) by lia.
  rewrite (Znth_app_l l 0 (Zlength l - 1) 0 HZ) in *.
  assumption.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process. entailer!.
  assert (Hlen0 : Zlength l = 0) by lia.
  assert (Hi : i = 0) by lia.
  rewrite Hi in *.
  rewrite count_upto_0 in *.
  unfold problem_64_spec.
  destruct l as [| a l'].
  - unfold count_regular_vowels_list, last_y_add. simpl. lia.
  - rewrite Zlength_cons in Hlen0. pose proof (Zlength_nonneg l'). lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process. entailer!.
  match goal with
  | [ H4 : Zlength l = len |- _ ] => rewrite <- H4 in *
  end.
  match goal with
  | [ Hi : i >= Zlength l, Hi2 : i <= Zlength l |- _ ] =>
      assert (Hieq : i = Zlength l) by lia; rewrite Hieq in *
  end.
  rewrite count_upto_full in *.
  assert (HZ : 0 <= Zlength l - 1 < Zlength l) by lia.
  rewrite (Znth_app_l l 0 (Zlength l - 1) 0 HZ) in *.
  apply return_helper_other; try lia; assumption.
Qed.
