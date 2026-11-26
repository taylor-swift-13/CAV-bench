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
From SimpleC.EE.CAV.verify_20260621_01025530719_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

(* Inline helper lemmas for the ascii set bridge and Znth facts.
   The runner for this case does not compile a separate lib file. *)

Lemma list_ascii_of_string_string_of_list_eq :
  forall (l : list Z),
    list_ascii_of_string (string_of_list l) = map ascii_of l.
Proof.
  induction l; simpl; auto.
  rewrite IHl; reflexivity.
Qed.

Lemma ascii_of_inj :
  forall (z1 z2 : Z),
    0 <= z1 < 256 ->
    0 <= z2 < 256 ->
    ascii_of z1 = ascii_of z2 ->
    z1 = z2.
Proof.
  intros z1 z2 Hz1 Hz2 Heq.
  unfold ascii_of in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  assert (H256 : (Z.to_nat 256 = 256)%nat) by reflexivity.
  assert (Hz1n : (Z.to_nat z1 < 256)%nat).
  { rewrite <- H256.
    assert (Hiff : z1 < 256 <-> (Z.to_nat z1 < Z.to_nat 256)%nat) by (apply Z2Nat.inj_lt; lia).
    apply Hiff. lia. }
  assert (Hz2n : (Z.to_nat z2 < 256)%nat).
  { rewrite <- H256.
    assert (Hiff : z2 < 256 <-> (Z.to_nat z2 < Z.to_nat 256)%nat) by (apply Z2Nat.inj_lt; lia).
    apply Hiff. lia. }
  rewrite nat_ascii_embedding in Heq by auto.
  rewrite nat_ascii_embedding in Heq by auto.
  apply Z2Nat.inj; lia.
Qed.

Lemma In_Znth :
  forall (l : list Z) (x : Z),
    In x l ->
    exists i : Z, 0 <= i < Zlength l /\ Znth i l 0 = x.
Proof.
  intros l x Hin.
  apply In_nth with (d := 0) in Hin.
  destruct Hin as [n [Hn Hx]].
  exists (Z.of_nat n).
  split.
  - rewrite Zlength_correct; lia.
  - unfold Znth. rewrite Nat2Z.id by lia. assumption.
Qed.

Lemma Znth_In :
  forall (l : list Z) (i : Z) (d : Z),
    0 <= i < Zlength l ->
    In (Znth i l d) l.
Proof.
  intros.
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in H.
  rewrite <- Nat2Z.id.
  rewrite <- (Z2Nat.inj_lt i (Z.of_nat (length l))) by lia.
  lia.
Qed.

Lemma Znth_app_inl :
  forall (l : list Z) (i : Z) (d : Z),
    0 <= i < Zlength l ->
    Znth i (app l (d :: nil)) d = Znth i l d.
Proof.
  intros.
  unfold Znth.
  rewrite app_nth1.
  - reflexivity.
  - rewrite Zlength_correct in H.
    rewrite <- Nat2Z.id.
    rewrite <- (Z2Nat.inj_lt i (Z.of_nat (length l))) by lia.
    lia.
Qed.

Lemma same_chars_set_to_ascii_eq :
  forall (l0 l1 : list Z),
    ascii_range l0 ->
    ascii_range l1 ->
    same_chars_set l0 l1 ->
    forall (c : ascii),
      In c (list_ascii_of_string (string_of_list l0)) <->
      In c (list_ascii_of_string (string_of_list l1)).
Proof.
  intros l0 l1 Hr0 Hr1 Hset c.
  rewrite !list_ascii_of_string_string_of_list_eq.
  split; intro Hin.
  - apply in_map_iff in Hin. destruct Hin as [z [Heq Hzl]].
    apply in_map_iff. exists z. split.
    + auto.
    + unfold same_chars_set, same_chars_all, same_chars_prefix, char_in in Hset.
      destruct Hset as [H01 H10].
      apply In_Znth in Hzl. destruct Hzl as [i [Hi Hz]].
      rewrite <- Hz. apply H01. lia.
  - apply in_map_iff in Hin. destruct Hin as [z [Heq Hzl]].
    apply in_map_iff. exists z. split.
    + auto.
    + unfold same_chars_set, same_chars_all, same_chars_prefix, char_in in Hset.
      destruct Hset as [H01 H10].
      apply In_Znth in Hzl. destruct Hzl as [i [Hi Hz]].
      rewrite <- Hz. apply H10. lia.
Qed.

Lemma diff_l1_notin_l0_to_ascii_neq :
  forall (l0 l1 : list Z) (c : Z),
    ascii_range l0 ->
    ascii_range l1 ->
    In c l1 ->
    ~ In c l0 ->
    ~ (forall (a : ascii),
         In a (list_ascii_of_string (string_of_list l0)) <->
         In a (list_ascii_of_string (string_of_list l1))).
Proof.
  intros l0 l1 c Hr0 Hr1 Hin1 Hnot Hcontra.
  rewrite !list_ascii_of_string_string_of_list_eq in Hcontra.
  specialize (Hcontra (ascii_of c)).
  assert (Hin1' : In (ascii_of c) (map ascii_of l1)) by (apply in_map; auto).
  assert (Hnot0 : ~ In (ascii_of c) (map ascii_of l0)).
  { intro Hin0.
    apply in_map_iff in Hin0 as [z [Heq Hzl]].
    apply In_Znth in Hin1. destruct Hin1 as [j [Hj Hcj]].
    assert (Hzl0 : In z l0) by auto.
    apply In_Znth in Hzl. destruct Hzl as [k [Hk Hz]].
    assert (Hzc : z = c).
    { apply ascii_of_inj.
      - assert (Hzrng : 0 <= z < 256) by (rewrite <- Hz; apply Hr0; lia). lia.
      - assert (Hcrng : 0 <= c < 256) by (rewrite <- Hcj; apply Hr1; lia). lia.
      - rewrite Heq. symmetry. auto. }
    rewrite Hzc in Hzl0. contradiction. }
  tauto.
Qed.

Lemma diff_l0_notin_l1_to_ascii_neq :
  forall (l0 l1 : list Z) (c : Z),
    ascii_range l0 ->
    ascii_range l1 ->
    In c l0 ->
    ~ In c l1 ->
    ~ (forall (a : ascii),
         In a (list_ascii_of_string (string_of_list l0)) <->
         In a (list_ascii_of_string (string_of_list l1))).
Proof.
  intros l0 l1 c Hr0 Hr1 Hin0 Hnot Hcontra.
  rewrite !list_ascii_of_string_string_of_list_eq in Hcontra.
  specialize (Hcontra (ascii_of c)).
  assert (Hin0' : In (ascii_of c) (map ascii_of l0)) by (apply in_map; auto).
  assert (Hnot1 : ~ In (ascii_of c) (map ascii_of l1)).
  { intro Hin1.
    apply in_map_iff in Hin1 as [z [Heq Hzl]].
    apply In_Znth in Hin0. destruct Hin0 as [j [Hj Hcj]].
    assert (Hzl1 : In z l1) by auto.
    apply In_Znth in Hzl. destruct Hzl as [k [Hk Hz]].
    assert (Hzc : z = c).
    { apply ascii_of_inj.
      - assert (Hzrng : 0 <= z < 256) by (rewrite <- Hz; apply Hr1; lia). lia.
      - assert (Hcrng : 0 <= c < 256) by (rewrite <- Hcj; apply Hr0; lia). lia.
      - rewrite Heq. symmetry. auto. }
    rewrite Hzc in Hzl1. contradiction. }
  tauto.
Qed.

Lemma char_full_Zlength_l :
  forall (p : Z) (n : Z) (l : list Z),
    CharArray.full p (n + 1) (app l (0 :: nil)) |-- “ (Zlength l = n) ”.
Proof.
  intros.
  prop_apply (CharArray.full_Zlength p (n + 1) (app l (0 :: nil))).
  Intros.
  rewrite Zlength_app_cons in H.
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  - subst retval retval_2. entailer!.
  - unfold same_chars_prefix, char_in; intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength s0_pre (n0 + 1) (app l0 (0 :: nil))).
  Intros.
  assert (HZl0 : Zlength l0 = n0) by (rewrite Zlength_app_cons in H13; lia).
  entailer!.
  unfold same_chars_prefix, char_in. intros k [Hlo Hhi].
  destruct (Z_lt_ge_dec k i).
  - apply (H8 k). lia.
  - assert (k = i) by lia. subst k.
    rewrite <- Znth_app_inl by lia.
    apply H2.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  prop_apply (char_full_Zlength_l s0_pre n0 l0).
  Intros_p HZl0.
  prop_apply (char_full_Zlength_l s1_pre n1 l1).
  Intros_p HZl1.
  assert (Hi : i = n0) by lia. subst i.
  entailer!.
  - unfold same_chars_prefix, char_in; intros; lia.
  - unfold same_chars_all. rewrite HZl0. auto.
  - rewrite <- HZl1. apply Zlength_nonneg.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  prop_apply (char_full_Zlength_l s1_pre n1 l1).
  Intros_p HZl1.
  entailer!.
  unfold same_chars_prefix, char_in. intros k [Hlo Hhi].
  destruct (Z_lt_ge_dec k i).
  - apply (H9 k). lia.
  - assert (k = i) by lia. subst k.
    rewrite <- Znth_app_inl by lia.
    apply H2.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  prop_apply (char_full_Zlength_l s0_pre n0 l0). Intros_p HZl0.
  prop_apply (char_full_Zlength_l s1_pre n1 l1). Intros_p HZl1.
  assert (Hi : i = n1) by lia. subst i.
  entailer!.
  - unfold no_zero in H5. destruct H5 as [_ Hnz].
    intros k Hk. rewrite <- HZl1 in Hk. apply Hnz. lia.
  - unfold no_zero in H4. destruct H4 as [_ Hnz].
    intros k Hk. rewrite <- HZl0 in Hk. apply Hnz. lia.
  - unfold problem_54_spec. simpl.
    assert (Hset : same_chars_set l0 l1).
    { unfold same_chars_set. split; auto.
      unfold same_chars_all. rewrite HZl1. auto. }
    split.
    + intros _. apply same_chars_set_to_ascii_eq; auto.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  prop_apply (char_full_Zlength_l s0_pre n0 l0). Intros_p HZl0.
  prop_apply (char_full_Zlength_l s1_pre n1 l1). Intros_p HZl1.
  entailer!.
  - unfold no_zero in H10. destruct H10 as [_ Hnz].
    intros k Hk. rewrite <- HZl1 in Hk. apply Hnz. lia.
  - unfold no_zero in H9. destruct H9 as [_ Hnz].
    intros k Hk. rewrite <- HZl0 in Hk. apply Hnz. lia.
  - unfold problem_54_spec. simpl.
    assert (Hc : In (Znth i l1 0) l1) by (apply Znth_In; rewrite HZl1; lia).
    assert (Heq : Znth i (l1 ++ 0 :: nil) 0 = Znth i l1 0).
    { apply Znth_app_inl. rewrite HZl1. lia. }
    assert (Hnot0 : ~ In (Znth i l1 0) l0).
    { intro Hin. apply H1. unfold char_in. rewrite Heq. auto. }
    split.
    + intros Hb. discriminate Hb.
    + intros Hascii. exfalso.
      apply (diff_l1_notin_l0_to_ascii_neq l0 l1 (Znth i l1 0)); auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  prop_apply (char_full_Zlength_l s0_pre n0 l0). Intros_p HZl0.
  prop_apply (char_full_Zlength_l s1_pre n1 l1). Intros_p HZl1.
  entailer!.
  - unfold no_zero in H9. destruct H9 as [_ Hnz].
    intros k Hk. rewrite <- HZl1 in Hk. apply Hnz. lia.
  - unfold no_zero in H8. destruct H8 as [_ Hnz].
    intros k Hk. rewrite <- HZl0 in Hk. apply Hnz. lia.
  - unfold problem_54_spec. simpl.
    assert (Hc : In (Znth i l0 0) l0) by (apply Znth_In; rewrite HZl0; lia).
    assert (Heq : Znth i (l0 ++ 0 :: nil) 0 = Znth i l0 0).
    { apply Znth_app_inl. rewrite HZl0. lia. }
    assert (Hnot1 : ~ In (Znth i l0 0) l1).
    { intro Hin. apply H1. unfold char_in. rewrite Heq. auto. }
    split.
    + intros Hb. discriminate Hb.
    + intros Hascii. exfalso.
      apply (diff_l0_notin_l1_to_ascii_neq l0 l1 (Znth i l0 0)); auto.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process. Intros.
  split_pures.
  all: try (dump_pre_spatial; auto; lia).
  - Intros_r k. dump_pre_spatial. intros Hk.
    match goal with
    | [ Hn : Zlength l0 = n0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
        rewrite <- Hn; apply Hnz; lia
    end.
  - apply andp_right.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l0 = n0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; lia
      end.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l0 = n0, Hpos : 0 < Zlength l0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; rewrite <- Hn in Hpos; rewrite Zlength_correct in Hpos; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process. Intros.
  split_pures.
  all: try (dump_pre_spatial; auto; lia).
  - Intros_r k. dump_pre_spatial. intros Hk.
    match goal with
    | [ Hn : Zlength l1 = n1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
        rewrite <- Hn; apply Hnz; lia
    end.
  - apply andp_right.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l1 = n1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; lia
      end.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l1 = n1, Hpos : 0 < Zlength l1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; rewrite <- Hn in Hpos; rewrite Zlength_correct in Hpos; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process. Intros.
  split_pures.
  all: try (dump_pre_spatial; auto; lia).
  - Intros_r k. dump_pre_spatial. intros Hk.
    match goal with
    | [ Hn : Zlength l1 = n1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
        rewrite <- Hn; apply Hnz; lia
    end.
  - apply andp_right.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l1 = n1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; lia
      end.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l1 = n1, Hpos : 0 < Zlength l1, Hnz : forall i, 0 <= i < Zlength l1 -> Znth i l1 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; rewrite <- Hn in Hpos; rewrite Zlength_correct in Hpos; lia
      end.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process. Intros.
  split_pures.
  all: try (dump_pre_spatial; auto; lia).
  - Intros_r k. dump_pre_spatial. intros Hk.
    match goal with
    | [ Hn : Zlength l0 = n0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
        rewrite <- Hn; apply Hnz; lia
    end.
  - apply andp_right.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l0 = n0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; lia
      end.
    + dump_pre_spatial.
      match goal with
      | [ Hn : Zlength l0 = n0, Hpos : 0 < Zlength l0, Hnz : forall i, 0 <= i < Zlength l0 -> Znth i l0 0 <> 0 |- _ ] =>
          rewrite <- Hn; apply Hnz; rewrite <- Hn in Hpos; rewrite Zlength_correct in Hpos; lia
      end.
Qed.


