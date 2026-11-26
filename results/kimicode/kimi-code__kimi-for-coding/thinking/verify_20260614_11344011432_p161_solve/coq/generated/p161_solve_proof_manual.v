Require Import Coq.ZArith.ZArith.
Require Import Coq.NArith.NArith.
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
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.CAV.verify_20260614_11344011432_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p161_solve.
Require Import string_bridge.
Local Open Scope sac.

Lemma Zlength_to_nat (l : list Z) : Z.to_nat (Zlength l) = length l.
Proof.
  rewrite Zlength_correct. apply Nat2Z.id.
Qed.

(* ------------------------------------------------------------------ *)
(* Local helper lemmas about the spec and the C-level predicates.     *)
(* ------------------------------------------------------------------ *)

Lemma signed_last_nbits_8_eq_local :
  forall c, 0 <= c <= 127 -> signed_last_nbits c 8 = c.
Proof.
  intros.
  apply signed_last_nbits_eq; [ reflexivity | ].
  split; [ | lia ].
  replace 128 with (2 ^ 7) by reflexivity.
  enough (2 ^ 7 > 127) by lia.
  reflexivity.
Qed.

Lemma contains_letter_list_step_local_aux :
  forall (l : list Z) (n : nat),
    (n < length l)%nat ->
    forall (i : Z), Z.to_nat i = n -> 0 <= i < Zlength l ->
    contains_letter_list (firstn (S n) l) =
      (contains_letter_list (firstn n l) || is_letter_zb (Znth i l 0))%bool.
Proof.
  intros l n Hlen i Hi Hi2.
  revert l n i Hlen Hi Hi2.
  induction l as [|z l0 IH]; intros.
  - simpl in Hlen; lia.
  - destruct n as [|n].
    + assert (i = 0).
      { apply Z2Nat.inj; [lia | lia | rewrite Hi; reflexivity]. }
      subst i. simpl.
      rewrite Znth0_cons.
      rewrite Bool.orb_false_r. reflexivity.
    + assert (i <> 0). { intro Hi0. subst i. discriminate Hi. }
      assert (i > 0) by lia.
      assert (Hn: Z.to_nat (i - 1) = n).
      { rewrite Z2Nat.inj_sub by lia. simpl. rewrite Hi. lia. }
      assert (E1: firstn (S (S n)) (z :: l0) = z :: firstn (S n) l0) by reflexivity.
      assert (E2: firstn (S n) (z :: l0) = z :: firstn n l0) by reflexivity.
      rewrite E1, E2.
      Opaque firstn. simpl. Transparent firstn.
      rewrite Znth_cons by lia.
      fold (firstn (S n) l0).
      assert (HE: contains_letter_list (firstn (S n) l0) =
        (contains_letter_list (firstn n l0) || is_letter_zb (Znth (i - 1) l0 0))%bool).
      { apply IH with (i := i - 1);
          [ simpl in Hlen; lia
          | exact Hn
          | rewrite Zlength_cons in Hi2; lia ]. }
      rewrite HE. rewrite Bool.orb_assoc. reflexivity.
Qed.

Lemma contains_letter_list_step_local :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    contains_letter_list (firstn (Z.to_nat (i + 1)) l) =
      (contains_letter_list (firstn (Z.to_nat i) l) || is_letter_zb (Znth i l 0))%bool.
Proof.
  intros l i H.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  assert (Hlen: (Z.to_nat i < length l)%nat).
  { assert (length l = Z.to_nat (Zlength l)) by (symmetry; apply Zlength_to_nat).
    lia. }
  rewrite contains_letter_list_step_local_aux with (n := Z.to_nat i) (i := i);
    [reflexivity | exact Hlen | reflexivity | lia].
Qed.

Lemma is_letter_zb_true_iff_local :
  forall c, is_letter_zb c = true <-> (65 <= c <= 90) \/ (97 <= c <= 122).
Proof.
  intros; unfold is_letter_zb, is_lower_zb, is_upper_zb.
  destruct (Z.leb 97 c) eqn:H1; destruct (Z.leb c 122) eqn:H2;
    destruct (Z.leb 65 c) eqn:H3; destruct (Z.leb c 90) eqn:H4;
      split; try (intros _; lia); try discriminate; try (intros []; lia).
Qed.

Lemma is_lower_zb_true_iff_local :
  forall c, is_lower_zb c = true <-> 97 <= c <= 122.
Proof.
  intros; unfold is_lower_zb.
  destruct (Z.leb 97 c) eqn:H1; destruct (Z.leb c 122) eqn:H2;
    split; try (intros _; lia); try discriminate; try lia.
Qed.

Lemma is_upper_zb_true_iff_local :
  forall c, is_upper_zb c = true <-> 65 <= c <= 90.
Proof.
  intros; unfold is_upper_zb.
  destruct (Z.leb 65 c) eqn:H1; destruct (Z.leb c 90) eqn:H2;
    split; try (intros _; lia); try discriminate; try lia.
Qed.

Lemma contains_letter_prefix_letter_local :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    is_letter_zb (Znth i l 0) = true ->
    contains_letter_prefix (i + 1) l = 1.
Proof.
  intros.
  unfold contains_letter_prefix.
  rewrite contains_letter_list_step_local by lia.
  rewrite H0.
  rewrite Bool.orb_true_r.
  reflexivity.
Qed.

Lemma contains_letter_prefix_not_letter_local :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    is_letter_zb (Znth i l 0) = false ->
    contains_letter_prefix (i + 1) l = contains_letter_prefix i l.
Proof.
  intros.
  unfold contains_letter_prefix.
  rewrite contains_letter_list_step_local by lia.
  rewrite H0.
  rewrite Bool.orb_false_r.
  reflexivity.
Qed.

Lemma contains_letter_prefix_full_local :
  forall (l : list Z), Zlength l >= 0 ->
    contains_letter_prefix (Zlength l) l = contains_letter l.
Proof.
  intros.
  unfold contains_letter_prefix, contains_letter.
  replace (Z.to_nat (Zlength l)) with (length l).
  - rewrite firstn_all. destruct (contains_letter_list l); reflexivity.
  - symmetry; apply Zlength_to_nat.
Qed.

Lemma flip_char_lower_local :
  forall c, 97 <= c <= 122 -> flip_char c = c - 32.
Proof.
  intros c H; unfold flip_char, is_lower_zb.
  destruct (Z.leb 97 c) eqn:H1;
    [ | exfalso; apply Z.leb_gt in H1; lia ].
  destruct (Z.leb c 122) eqn:H2;
    [ reflexivity | exfalso; apply Z.leb_gt in H2; lia ].
Qed.

Lemma flip_char_upper_local :
  forall c, 65 <= c <= 90 -> flip_char c = c + 32.
Proof.
  intros c H; unfold flip_char, is_lower_zb, is_upper_zb.
  destruct (Z.leb 97 c) eqn:H1.
  - exfalso. apply Z.leb_le in H1. lia.
  - destruct (Z.leb 65 c) eqn:H2;
      [ | exfalso; apply Z.leb_gt in H2; lia ].
    destruct (Z.leb c 90) eqn:H3;
      [ reflexivity | exfalso; apply Z.leb_gt in H3; lia ].
Qed.

Lemma flip_char_other_local :
  forall c, ~ ((65 <= c <= 90) \/ (97 <= c <= 122)) -> flip_char c = c.
Proof.
  intros; unfold flip_char, is_lower_zb, is_upper_zb.
  destruct (Z.leb 97 c) eqn:H1; destruct (Z.leb c 122) eqn:H2;
    destruct (Z.leb 65 c) eqn:H3; destruct (Z.leb c 90) eqn:H4;
      try lia; reflexivity.
Qed.

Lemma nat_of_ascii_ascii_of :
  forall c : Z, 0 <= c < 256 -> nat_of_ascii (ascii_of c) = Z.to_nat c.
Proof.
  intros c H. unfold ascii_of.
  rewrite nat_ascii_embedding.
  - reflexivity.
  - assert (Z.to_nat c <= Z.to_nat 255)%nat.
    { assert (H1 : 0 <= 255) by lia.
      apply (proj1 ((Z2Nat.inj_le c 255) (proj1 H) H1)); lia. }
    replace (Z.to_nat 255) with 255%nat in H0 by reflexivity.
    lia.
Qed.

Lemma ascii_leb_true_iff :
  forall a b : ascii,
    Ascii.leb a b = true <-> (nat_of_ascii a <= nat_of_ascii b)%nat.
Proof.
  intros a b. unfold Ascii.leb, Ascii.compare, nat_of_ascii.
  rewrite N2Nat.inj_compare.
  split.
  - intro H. apply Nat.compare_le_iff. intro HC.
    destruct (PeanoNat.Nat.compare (N.to_nat (N_of_ascii a))
                                   (N.to_nat (N_of_ascii b))) eqn:E;
      auto; try discriminate.
  - intro H. apply Nat.compare_le_iff in H.
    destruct (PeanoNat.Nat.compare (N.to_nat (N_of_ascii a))
                                   (N.to_nat (N_of_ascii b))) eqn:E;
      auto; contradiction.
Qed.

Lemma is_lower_alpha_ascii_of_local :
  forall c, 0 <= c < 256 ->
    is_lower_alpha (ascii_of c) = is_lower_zb c.
Proof.
  intros c H. apply eq_true_iff_eq. split.
  - intro Hb. unfold is_lower_alpha in Hb. apply andb_true_iff in Hb as [H1 H2].
    apply ascii_leb_true_iff in H1, H2.
    rewrite nat_of_ascii_ascii_of in H1, H2 by lia.
    unfold is_lower_zb. apply andb_true_iff. split.
    + apply Z.leb_le. replace 97%Z with (Z.of_nat 97%nat) by reflexivity.
      rewrite <- (Z2Nat.id c) by lia. apply Nat2Z.inj_le. auto.
    + apply Z.leb_le. replace 122%Z with (Z.of_nat 122%nat) by reflexivity.
      rewrite <- (Z2Nat.id c) by lia. apply Nat2Z.inj_le. auto.
  - intro Hb. unfold is_lower_alpha. apply andb_true_iff.
    unfold is_lower_zb in Hb. apply andb_true_iff in Hb as [H1 H2].
    apply Z.leb_le in H1, H2.
    split; apply ascii_leb_true_iff; rewrite nat_of_ascii_ascii_of by lia;
      [ replace (nat_of_ascii "a") with 97%nat by reflexivity;
        apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia
      | replace (nat_of_ascii "z") with 122%nat by reflexivity;
        apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia ].
Qed.

Lemma is_upper_alpha_ascii_of_local :
  forall c, 0 <= c < 256 ->
    is_upper_alpha (ascii_of c) = is_upper_zb c.
Proof.
  intros c H. apply eq_true_iff_eq. split.
  - intro Hb. unfold is_upper_alpha in Hb. apply andb_true_iff in Hb as [H1 H2].
    apply ascii_leb_true_iff in H1, H2.
    rewrite nat_of_ascii_ascii_of in H1, H2 by lia.
    unfold is_upper_zb. apply andb_true_iff. split.
    + apply Z.leb_le. replace 65%Z with (Z.of_nat 65%nat) by reflexivity.
      rewrite <- (Z2Nat.id c) by lia. apply Nat2Z.inj_le. auto.
    + apply Z.leb_le. replace 90%Z with (Z.of_nat 90%nat) by reflexivity.
      rewrite <- (Z2Nat.id c) by lia. apply Nat2Z.inj_le. auto.
  - intro Hb. unfold is_upper_alpha. apply andb_true_iff.
    unfold is_upper_zb in Hb. apply andb_true_iff in Hb as [H1 H2].
    apply Z.leb_le in H1, H2.
    split; apply ascii_leb_true_iff; rewrite nat_of_ascii_ascii_of by lia;
      [ replace (nat_of_ascii "A") with 65%nat by reflexivity;
        apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia
      | replace (nat_of_ascii "Z") with 90%nat by reflexivity;
        apply Nat2Z.inj_le; rewrite Z2Nat.id by lia; lia ].
Qed.

Lemma is_letter_dec_ascii_of_local :
  forall c, 0 <= c < 256 ->
    is_letter_dec (ascii_of c) = is_letter_zb c.
Proof.
  intros. unfold is_letter_dec, is_letter_zb.
  rewrite is_lower_alpha_ascii_of_local by lia.
  rewrite is_upper_alpha_ascii_of_local by lia.
  reflexivity.
Qed.

Lemma change_case_ascii_of_local :
  forall c, 0 <= c < 256 ->
    change_case (ascii_of c) = ascii_of (flip_char c).
Proof.
  intros. unfold change_case, flip_char, my_uppercase, my_lowercase.
  rewrite is_lower_alpha_ascii_of_local by lia.
  rewrite is_upper_alpha_ascii_of_local by lia.
  destruct (is_lower_zb c) eqn:H1.
  - apply is_lower_zb_true_iff_local in H1.
    rewrite nat_of_ascii_ascii_of by lia.
    unfold ascii_of. rewrite Z2Nat.inj_sub by lia.
    reflexivity.
  - destruct (is_upper_zb c) eqn:H2.
    + apply is_upper_zb_true_iff_local in H2.
      rewrite nat_of_ascii_ascii_of by lia.
      unfold ascii_of. rewrite Z2Nat.inj_add by lia.
      reflexivity.
    + reflexivity.
Qed.

Lemma ascii_range_tail_local :
  forall c l, ascii_range (c :: l) -> ascii_range l.
Proof.
  intros c l H i Hi.
  assert (Hgt : i + 1 > 0) by lia.
  pose proof (Znth_cons 0 (i + 1) c l Hgt) as Hidx.
  replace (i + 1 - 1) with i in Hidx by lia.
  rewrite <- Hidx.
  apply H. rewrite Zlength_cons; lia.
Qed.

Lemma map_ascii_of_flip_char_local :
  forall l, ascii_range l ->
    map ascii_of (map flip_char l) = map change_case (map ascii_of l).
Proof.
  intros l H. induction l as [|c l IH]; [ reflexivity | ].
  simpl.
  assert (Hlr : ascii_range l) by (apply (ascii_range_tail_local c l H)).
  rewrite IH by exact Hlr.
  rewrite change_case_ascii_of_local
    by (replace c with (Znth 0 (c :: l) 0) by reflexivity;
        apply H; rewrite Zlength_cons; lia).
  reflexivity.
Qed.

Lemma list_ascii_of_string_string_of_list_local :
  forall l, list_ascii_of_string (string_of_list l) = map ascii_of l.
Proof.
  induction l; [ reflexivity | simpl; rewrite IHl; reflexivity ].
Qed.

Lemma string_of_list_ascii_map_ascii_of_local :
  forall l, string_of_list_ascii (map ascii_of l) = string_of_list l.
Proof.
  induction l; [ reflexivity | simpl; rewrite IHl; reflexivity ].
Qed.

Lemma contains_letter_dec_map_ascii_of_local :
  forall l, ascii_range l ->
    contains_letter_dec (map ascii_of l) = contains_letter_list l.
Proof.
  induction l as [|c l IH]; [ reflexivity | ].
  intros H. simpl.
  rewrite is_letter_dec_ascii_of_local by (apply H; rewrite Zlength_cons; lia).
  rewrite IH by (unfold ascii_range in *; intros i Hi; apply H; rewrite Zlength_cons; lia).
  reflexivity.
Qed.

Lemma ascii_range_flip_char_local :
  forall c, 0 <= c <= 127 -> 0 <= flip_char c <= 127.
Proof.
  intros. unfold flip_char.
  destruct (is_lower_zb c) eqn:H1;
    [ apply is_letter_zb_true_iff_local in H1 as [H1 | H1]; lia | ].
  destruct (is_upper_zb c) eqn:H2;
    [ apply is_letter_zb_true_iff_local in H2 as [H2 | H2]; lia | ].
  lia.
Qed.

Lemma ascii_range_map_flip_char_local :
  forall l, ascii_range l -> ascii_range (map flip_char l).
Proof.
  intros l H i Hi.
  rewrite Zlength_map in Hi.
  rewrite Znth_map by (apply H; auto).
  apply ascii_range_flip_char_local.
  apply H; auto.
Qed.

Lemma problem_161_spec_flip_local :
  forall l out,
    ascii_range l ->
    contains_letter l = 1 ->
    Zlength out = Zlength l ->
    (forall k, 0 <= k < Zlength l -> Znth k out 0 = flip_char (Znth k l 0)) ->
    problem_161_spec l out.
Proof.
  intros. unfold problem_161_spec, solve_impl.
  rewrite contains_letter_dec_map_ascii_of_local by auto.
  rewrite H0.
  rewrite string_of_list_ascii_map_ascii_of_local.
  rewrite map_ascii_of_flip_char_local by auto.
  rewrite string_of_list_ascii_map_ascii_of_local.
  reflexivity.
Qed.

Lemma problem_161_spec_rev_local :
  forall l out,
    ascii_range l ->
    contains_letter l = 0 ->
    Zlength out = Zlength l ->
    (forall k, 0 <= k < Zlength l -> Znth k out 0 = Znth (Zlength l - 1 - k) l 0) ->
    problem_161_spec l out.
Proof.
  intros. unfold problem_161_spec, solve_impl.
  rewrite contains_letter_dec_map_ascii_of_local by auto.
  rewrite H0.
  rewrite string_of_list_ascii_map_ascii_of_local.
  rewrite rev_map.
  rewrite <- map_rev.
  enough (out = rev l) by (rewrite H3; reflexivity).
  apply Znth_eq_ext.
  - rewrite Zlength_rev; auto.
  - intros k Hk.
    rewrite Zlength_rev in Hk.
    rewrite Znth_rev by auto.
    rewrite H2 by auto.
    f_equal; lia.
Qed.

Lemma rev_Znth_local :
  forall (l : list Z) k,
    0 <= k < Zlength l ->
    Znth k (rev l) 0 = Znth (Zlength l - 1 - k) l 0.
Proof.
  intros. rewrite Znth_rev by auto. f_equal; lia.
Qed.

(* ------------------------------------------------------------------ *)
(* Entailment witnesses                                               *)
(* ------------------------------------------------------------------ *)

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process. subst retval_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full retval (len + 1)).
    cancel ((&("n")) # Int |-> len).
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    unfold contains_letter_prefix; simpl; reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia.
    rewrite contains_letter_prefix_letter_local with (l := l) (i := i); auto.
    apply is_letter_zb_true_iff_local; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia.
    rewrite contains_letter_prefix_letter_local with (l := l) (i := i); auto.
    apply is_letter_zb_true_iff_local; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia.
    rewrite contains_letter_prefix_not_letter_local with (l := l) (i := i); auto.
    apply not_true_is_false.
    rewrite is_letter_zb_true_iff_local; intro HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia.
    rewrite contains_letter_prefix_not_letter_local with (l := l) (i := i); auto.
    apply not_true_is_false.
    rewrite is_letter_zb_true_iff_local; intro HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia.
    rewrite contains_letter_prefix_not_letter_local with (l := l) (i := i); auto.
    apply not_true_is_false.
    rewrite is_letter_zb_true_iff_local; intro HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  assert (i = len) by lia; subst i.
  Exists nil.
  split_pure_spatial.
  - sep_apply CharArray.undef_full_to_undef_seg.
    rewrite (CharArray.full_empty out 0).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    intros k [Hk1 Hk2]; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof.
  pre_process.
  remember (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      rewrite (signed_last_nbits_8_eq_local (Znth i (app l (cons 0 nil)) 0)); try lia.
      rewrite flip_char_other_local; [ reflexivity | ].
      intro HH; rewrite is_letter_zb_true_iff_local in HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof.
  pre_process.
  remember (Znth i (app l (cons 0 nil)) 0) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      rewrite flip_char_other_local; [ reflexivity | ].
      intro HH; rewrite is_letter_zb_true_iff_local in HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof.
  pre_process.
  remember (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      rewrite (signed_last_nbits_8_eq_local (Znth i (app l (cons 0 nil)) 0)); try lia.
      rewrite flip_char_other_local; [ reflexivity | ].
      intro HH; rewrite is_letter_zb_true_iff_local in HH; destruct HH; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof.
  pre_process.
  remember ((Znth i (app l (cons 0 nil)) 0) - 32) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      rewrite flip_char_lower_local; [ reflexivity | lia ].
Qed.

Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof.
  pre_process.
  remember ((Znth i (app l (cons 0 nil)) 0) + 32) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      rewrite flip_char_upper_local; [ reflexivity | lia ].
Qed.

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  assert (i = len) by lia; subst i.
  Exists nil.
  split_pure_spatial.
  - sep_apply CharArray.undef_full_to_undef_seg.
    rewrite (CharArray.full_empty out 0).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    intros k [Hk1 Hk2]; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  remember (Znth (len - 1 - i) (app l (cons 0 nil)) 0) as w.
  Exists (out_prefix_2 ++ (w :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (w :: nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try (rewrite Zlength_app; simpl; lia).
    intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by lia. apply H2; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by lia. simpl.
      rewrite <- Heqw.
      reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_7_1 : p161_solve_entail_wit_7_1.
Proof.
  pre_process.
  assert (i = len) by lia; subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty out (len + 1)).
    rewrite sepcon_emp_equiv.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    + rewrite <- contains_letter_prefix_full_local; auto.
      rewrite H3; auto.
    + apply problem_161_spec_rev_local; auto.
      * rewrite <- contains_letter_prefix_full_local in H3 by auto.
        rewrite H3; reflexivity.
      * intros k Hk. rewrite H2 by auto. rewrite rev_Znth_local by auto. reflexivity.
      * intros k Hk. rewrite H2 by auto. rewrite rev_Znth_local by auto. auto.
Qed.

Lemma proof_of_p161_solve_entail_wit_7_2 : p161_solve_entail_wit_7_2.
Proof.
  pre_process.
  assert (i = len) by lia; subst i.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty out (len + 1)).
    rewrite sepcon_emp_equiv.
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    + rewrite <- contains_letter_prefix_full_local; auto.
      rewrite H3; auto.
    + apply problem_161_spec_flip_local; auto.
      * rewrite <- contains_letter_prefix_full_local in H3 by auto.
        rewrite H3; reflexivity.
      * intros k Hk. rewrite H2 by auto. reflexivity.
      * intros k Hk. rewrite H2 by auto. apply ascii_range_flip_char_local.
        apply H1; auto.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures; dump_pre_spatial; auto.
Qed.
