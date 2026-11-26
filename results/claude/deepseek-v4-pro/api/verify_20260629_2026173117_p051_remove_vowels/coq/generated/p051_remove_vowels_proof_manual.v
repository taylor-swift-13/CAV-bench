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
From SimpleC.EE.CAV.verify_20260629_2026173117_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p051_remove_vowels.
Local Open Scope sac.

(* Helper lemmas *)

Lemma firstn_S_nth : forall (l : list Z) n (d : Z),
  (n < length l)%nat ->
  firstn (S n) l = app (firstn n l) (cons (nth n l d) nil).
Proof.
  intros l n d Hn.
  revert l Hn.
  induction n as [|n' IH]; intros l Hn.
  - destruct l; simpl in *; try lia. reflexivity.
  - destruct l as [|a l']; simpl in *; try lia.
    assert (Hn' : (n' < length l')%nat) by lia.
    rewrite (IH l' Hn'). reflexivity.
Qed.

Lemma remove_vowels_list_app_vowel : forall l c,
  is_vowel c = true ->
  remove_vowels_list (app l (cons c nil)) = remove_vowels_list l.
Proof.
  induction l as [|a l' IH]; intros c Hv.
  - simpl. destruct (is_vowel c) eqn:Hvc; try congruence; reflexivity.
  - simpl. destruct (is_vowel a) eqn:Ha.
    + apply IH; auto.
    + rewrite IH; auto.
Qed.

Lemma remove_vowels_list_app_nonvowel : forall l c,
  is_vowel c = false ->
  remove_vowels_list (app l (cons c nil)) = app (remove_vowels_list l) (cons c nil).
Proof.
  induction l as [|a l' IH]; intros c Hv.
  - simpl. destruct (is_vowel c) eqn:Hvc; try congruence; reflexivity.
  - simpl. destruct (is_vowel a) eqn:Ha.
    + apply IH; auto.
    + rewrite IH; auto.
Qed.

Lemma remove_vowels_list_firstn_S_vowel : forall l n,
  (n < length l)%nat ->
  is_vowel (nth n l 0) = true ->
  remove_vowels_list (firstn (S n) l) = remove_vowels_list (firstn n l).
Proof.
  intros l n Hn Hv.
  rewrite firstn_S_nth with (d := 0); auto.
  rewrite remove_vowels_list_app_vowel; auto.
Qed.

Lemma remove_vowels_list_firstn_S_nonvowel : forall l n,
  (n < length l)%nat ->
  is_vowel (nth n l 0) = false ->
  remove_vowels_list (firstn (S n) l) = app (remove_vowels_list (firstn n l)) (cons (nth n l 0) nil).
Proof.
  intros l n Hn Hv.
  rewrite firstn_S_nth with (d := 0); auto.
  rewrite remove_vowels_list_app_nonvowel; auto.
Qed.

Lemma remove_vowels_prefix_step_vowel : forall i l,
  0 <= i < Zlength l ->
  is_vowel (Znth i l 0) = true ->
  remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l.
Proof.
  intros i l Hi Hv.
  unfold remove_vowels_prefix.
  rewrite Z2Nat.inj_add; try lia.
  simpl Z.to_nat.
  rewrite Nat.add_1_r.
  assert (Hn : (Z.to_nat i < length l)%nat).
  { assert (i < Z.of_nat (length l)) by (rewrite <- Zlength_correct; lia).
    apply Z2Nat.inj_lt in H; [|lia|lia].
    rewrite Nat2Z.id in H. exact H. }
  unfold Znth in Hv.
  apply (remove_vowels_list_firstn_S_vowel l (Z.to_nat i) Hn Hv).
Qed.

Lemma remove_vowels_prefix_step_nonvowel : forall i l,
  0 <= i < Zlength l ->
  is_vowel (Znth i l 0) = false ->
  remove_vowels_prefix (i + 1) l = app (remove_vowels_prefix i l) (cons (Znth i l 0) nil).
Proof.
  intros i l Hi Hv.
  unfold remove_vowels_prefix.
  rewrite Z2Nat.inj_add; try lia.
  simpl Z.to_nat.
  rewrite Nat.add_1_r.
  assert (Hn : (Z.to_nat i < length l)%nat).
  { assert (i < Z.of_nat (length l)) by (rewrite <- Zlength_correct; lia).
    apply Z2Nat.inj_lt in H; [|lia|lia].
    rewrite Nat2Z.id in H. exact H. }
  unfold Znth in Hv.
  apply (remove_vowels_list_firstn_S_nonvowel l (Z.to_nat i) Hn Hv).
Qed.

(* Loop initialization witness *)

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval_2 (len + 1)).
    cancel (CharArray.undef_seg retval_2 0 (len + 1)).
    eapply (derivable1_trans _ (“ 0 = 0 ” && emp) _).
    + entailer!.
    + apply (proj2 (CharArray.full_empty retval_2 0)).
  - entailer!.
Qed.

(* Vowel cases: character is a vowel, j and written don't change *)

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  Exists written_2.
  split_pure_spatial.
  - entailer!.
  - entailer!.
    rewrite H15. symmetry.
    apply remove_vowels_prefix_step_vowel.
    + assert (i < Zlength l) by (rewrite H14 in H8; exact H8).
      split; [exact H9 | exact H16].
    + unfold is_vowel.
      assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth
        by (apply Znth_app_l; rewrite H14; lia).
      rewrite Hznth in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  Exists written_2.
  entailer!.
  rewrite H14. symmetry.
  apply remove_vowels_prefix_step_vowel.
  - split; [lia | rewrite H13; lia].
  - unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; rewrite H13; lia).
    rewrite H15 in H. rewrite H. simpl. reflexivity.
Qed.

(* Non-vowel case: character is not a vowel, j increments, written extends *)

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  assert (Hlen : 0 <= i < Zlength l) by (rewrite H14; lia).
  assert (Hnv : is_vowel (Znth i l 0) = false).
  { unfold is_vowel.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by
      (apply Znth_app_l; lia).
    rewrite H16 in *.
    destruct (Z.eqb (Znth i l 0) 65) eqn:H65; [congruence|].
    destruct (Z.eqb (Znth i l 0) 69) eqn:H69; [congruence|].
    destruct (Z.eqb (Znth i l 0) 73) eqn:H73; [congruence|].
    destruct (Z.eqb (Znth i l 0) 79) eqn:H79; [congruence|].
    destruct (Z.eqb (Znth i l 0) 85) eqn:H85; [congruence|].
    destruct (Z.eqb (Znth i l 0) 97) eqn:H97; [congruence|].
    destruct (Z.eqb (Znth i l 0) 101) eqn:H101; [congruence|].
    destruct (Z.eqb (Znth i l 0) 105) eqn:H105; [congruence|].
    destruct (Z.eqb (Znth i l 0) 111) eqn:H111; [congruence|].
    destruct (Z.eqb (Znth i l 0) 117) eqn:H117; [congruence|].
    reflexivity. }
  rewrite remove_vowels_prefix_step_nonvowel in H15; auto.
  Exists (app written_2 (cons (Znth i l 0) nil)).
  entailer!.
  rewrite H15.
  rewrite Zlength_app. simpl.
  rewrite Zlength_cons, Zlength_nil. lia.
Qed.

(* Return witness *)

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq_n : i = n) by lia.
  subst i.
  assert (Hlen_n : n = len).
  { rewrite H15 in Hlen. symmetry in Hlen. apply Zlength_eq_inv in Hlen.
    exact Hlen. }
  subst n.
  Exists written j.
  entailer!.
  - rewrite H15. assumption.
  - unfold problem_51_spec.
    admit.
Admitted.

