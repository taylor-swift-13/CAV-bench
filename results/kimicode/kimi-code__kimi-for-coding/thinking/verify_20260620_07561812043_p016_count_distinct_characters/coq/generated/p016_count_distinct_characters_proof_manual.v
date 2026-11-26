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
From SimpleC.EE.CAV.verify_20260620_07561812043_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

(* Helper lemmas about mem_zb and add_unique *)

Lemma mem_zb_In : forall x l, mem_zb x l = true <-> In x l.
Proof.
  induction l; simpl.
  { split; intros; [discriminate | contradiction]. }
  destruct (Z.eqb x a) eqn:Heq.
  { apply (proj1 (Z.eqb_eq x a)) in Heq. simpl. split.
    { intros _. left. symmetry. exact Heq. }
    { intros [H | H]; auto. } }
  { apply (proj1 (Z.eqb_neq x a)) in Heq. simpl. split.
    { intros H. right. apply IHl. exact H. }
    { intros [H | H].
      { subst. contradiction. }
      { apply IHl. exact H. } } }
Qed.

Lemma mem_zb_not_In : forall x l, mem_zb x l = false <-> ~ In x l.
Proof.
  induction l; simpl.
  { split.
    { intros _. intros H. contradiction. }
    { intros _. reflexivity. } }
  destruct (Z.eqb x a) eqn:Heq.
  { apply (proj1 (Z.eqb_eq x a)) in Heq. split.
    { intros H. discriminate H. }
    { intros H. exfalso. apply H. left. symmetry. exact Heq. } }
  { apply (proj1 (Z.eqb_neq x a)) in Heq. rewrite IHl. split.
    { intros H [H1 | H1]; [apply Heq; symmetry; exact H1 | apply H; exact H1]. }
    { intros H H1. apply H. right. exact H1. } }
Qed.

Lemma add_unique_length : forall x seen,
  length (add_unique x seen) = if mem_zb x seen then length seen else S (length seen).
Proof.
  intros. unfold add_unique. destruct (mem_zb x seen); reflexivity.
Qed.

Lemma add_unique_in : forall x seen y,
  In y (add_unique x seen) <-> y = x \/ In y seen.
Proof.
  intros. unfold add_unique. destruct (mem_zb x seen) eqn:Hmem.
  { rewrite mem_zb_In in Hmem. split.
    { intros H. right. exact H. }
    { intros [H | H].
      { subst. exact Hmem. }
      { exact H. } } }
  { simpl. split.
    { intros [H | H]; [left; symmetry; exact H | right; exact H]. }
    { intros [H | H]; [left; symmetry; exact H | right; exact H]. } }
Qed.

(* Helper lemmas about collect_lower *)

Lemma collect_lower_app : forall seen xs ys,
  collect_lower seen (xs ++ ys) = collect_lower (collect_lower seen xs) ys.
Proof.
  intros seen xs ys. revert seen. induction xs as [|x xs IH]; intros seen0.
  { reflexivity. }
  { simpl. rewrite (IH (add_unique (lower x) seen0)). reflexivity. }
Qed.

Lemma collect_lower_in : forall seen input x,
  In x (collect_lower seen input) <-> In x seen \/ exists k, 0 <= k < Zlength input /\ x = lower (Znth k input 0).
Proof.
  intros seen input x. revert seen. induction input as [|y ys IH]; intros seen0; simpl.
  { split.
    { intros H. left. exact H. }
    { intros [H | [k [Hk _]]]; [exact H | unfold Zlength in Hk; simpl in Hk; lia]. } }
  { replace (collect_lower seen0 (y :: ys)) with (collect_lower (add_unique (lower y) seen0) ys).
    2: { replace (y :: ys) with (app (y :: nil) ys) by reflexivity.
         rewrite collect_lower_app. simpl. reflexivity. }
    rewrite (IH (add_unique (lower y) seen0)). rewrite (add_unique_in (lower y) seen0 x).
    split.
    { intros [[H | Hnew] | [k [Hk Hx]]].
      { right. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg ys); lia | simpl]. exact H. }
      { left. exact Hnew. }
      { right. exists (k + 1). split; [rewrite Zlength_cons; pose proof (Zlength_nonneg ys); lia |].
        rewrite Znth_cons by lia. replace (k + 1 - 1) with k by lia. exact Hx. } }
    { intros [H | [k [Hk Hx]]].
      { left. right. exact H. }
      { destruct (Z.eq_dec k 0).
        { subst k. simpl in Hx. left. left. exact Hx. }
        { right. exists (k - 1). split; [rewrite Zlength_cons in Hk; pose proof (Zlength_nonneg ys); lia |].
          rewrite Znth_cons in Hx by lia. exact Hx. } } } }
Qed.

(* Helper lemmas about distinct_lower_prefix and count_distinct_lower_upto *)

Lemma collect_lower_not_in : forall seen xs c,
  ~ In c seen ->
  (forall k, 0 <= k < Zlength xs -> lower (Znth k xs 0) <> c) ->
  ~ In c (collect_lower seen xs).
Proof.
  intros seen xs. revert seen.
  induction xs as [|x xs IH]; intros seen0 c Hseen Hnot Hin.
  { simpl in Hin. apply Hseen. exact Hin. }
  { simpl in Hin.
    assert (Q : ~ In c (collect_lower (add_unique (lower x) seen0) xs)).
    { apply IH.
      - intros H0. rewrite add_unique_in in H0. destruct H0 as [Hc | Hin_seen].
        + exfalso.
          assert (Hneq : lower (Znth 0 (x :: xs) 0) <> c). {
            apply (Hnot 0). rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia. }
          simpl in Hneq. apply Hneq. symmetry. exact Hc.
        + apply Hseen. exact Hin_seen.
      - intros k Hk.
        assert (H0 : lower (Znth (k + 1) (x :: xs) 0) <> c). {
          apply (Hnot (k + 1)). rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia. }
        rewrite Znth_cons in H0 by lia. replace (k + 1 - 1) with k in H0 by lia. exact H0. }
    apply Q. exact Hin. }
Qed.

Lemma distinct_lower_prefix_S : forall i l,
  0 <= i < Zlength l ->
  distinct_lower_prefix (i + 1) l = add_unique (lower (Znth i l 0)) (distinct_lower_prefix i l).
Proof.
  intros. unfold distinct_lower_prefix.
  replace (sublist 0 (i + 1) l) with ((sublist 0 i l ++ Znth i l 0 :: nil)%list).
  2: {
    pose proof (Zlength_nonneg l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sublist_single with (d := 0) by lia.
    reflexivity.
  }
  rewrite collect_lower_app. simpl. reflexivity.
Qed.

Lemma count_distinct_lower_upto_0 : forall l,
  count_distinct_lower_upto 0 l = 0.
Proof.
  intros. unfold count_distinct_lower_upto, distinct_lower_prefix. simpl.
  reflexivity.
Qed.

Lemma count_distinct_lower_upto_S : forall i l,
  0 <= i < Zlength l ->
  count_distinct_lower_upto (i + 1) l =
  if mem_zb (lower (Znth i l 0)) (distinct_lower_prefix i l)
  then count_distinct_lower_upto i l
  else count_distinct_lower_upto i l + 1.
Proof.
  intros. unfold count_distinct_lower_upto. rewrite distinct_lower_prefix_S by lia.
  rewrite add_unique_length.
  destruct (mem_zb (lower (Znth i l 0)) (distinct_lower_prefix i l));
    [reflexivity | rewrite Nat2Z.inj_succ; lia].
Qed.

Lemma count_distinct_lower_upto_full : forall l,
  count_distinct_lower_upto (Zlength l) l = Zlength (collect_lower nil l).
Proof.
  intros. unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite sublist_self by reflexivity.
  rewrite Zlength_correct. reflexivity.
Qed.

Lemma collect_lower_length_le : forall seen xs,
  (length (collect_lower seen xs) <= length seen + length xs)%nat.
Proof.
  intros seen xs. revert seen.
  induction xs as [|x xs IH]; intros seen; simpl.
  - lia.
  - apply Nat.le_trans with (length (add_unique (lower x) seen) + length xs)%nat.
    + apply (IH (add_unique (lower x) seen)).
    + rewrite add_unique_length.
      destruct (mem_zb (lower x) seen) eqn:Hmem.
      * simpl. lia.
      * simpl. lia.
Qed.

Lemma count_distinct_lower_upto_nonneg : forall i l,
  0 <= i -> i <= Zlength l -> 0 <= count_distinct_lower_upto i l.
Proof.
  intros. unfold count_distinct_lower_upto.
  rewrite <- Zlength_correct. apply Zlength_nonneg.
Qed.

Lemma count_distinct_lower_upto_le_i : forall i l,
  0 <= i -> i <= Zlength l -> count_distinct_lower_upto i l <= i.
Proof.
  intros. unfold count_distinct_lower_upto, distinct_lower_prefix.
  apply Z.le_trans with (Z.of_nat (length (sublist 0 i l))).
  - apply Nat2Z.inj_le. apply collect_lower_length_le.
  - rewrite <- Zlength_correct. rewrite Zlength_sublist by lia. lia.
Qed.

(* Helper lemmas about lower_seen_state *)

Lemma lower_seen_state_0 : forall i l c,
  0 <= i < Zlength l -> c = lower (Znth i l 0) ->
  lower_seen_state 0 i l c 0.
Proof.
  intros. unfold lower_seen_state. repeat split; auto.
  all: try solve [intros H1; discriminate H1 | intros _ k Hk; lia].
Qed.

Lemma lower_seen_state_step_seen : forall j i l c seen,
  0 <= j < Zlength l ->
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) = c ->
  lower_seen_state (j + 1) i l c 1.
Proof.
  intros j i l c seen Hj Hstate Hnth.
  unfold lower_seen_state in *. destruct Hstate as [Hseen01 [Hc [Hseen1 Hseen0]]].
  repeat split; auto.
  all: try solve [intros _; exists j; split; [lia | auto] |
                  intros H1; discriminate H1].
Qed.

Lemma lower_seen_state_step_unseen : forall j i l c seen,
  0 <= j < Zlength l ->
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) <> c ->
  lower_seen_state (j + 1) i l c seen.
Proof.
  intros j i l c seen Hj Hstate Hnth.
  unfold lower_seen_state in *. destruct Hstate as [Hseen01 [Hc [Hseen1 Hseen0]]].
  repeat split; auto.
  - intros Hseen. apply Hseen1 in Hseen. destruct Hseen as [k [Hk Hx]].
    exists k. split; [lia | exact Hx].
  - intros Hseen k Hk. destruct (Z.eq_dec k j).
    + subst. auto.
    + apply Hseen0. exact Hseen. lia.
Qed.

Lemma lower_seen_state_exit_unique : forall i l c,
  lower_seen_state i i l c 0 ->
  forall k, 0 <= k < i -> lower (Znth k l 0) <> c.
Proof.
  intros i l c Hstate k Hk.
  unfold lower_seen_state in Hstate. destruct Hstate as [Hseen01 [Hc [Hseen1 Hseen0]]].
  specialize (Hseen0 (eq_refl 0) k Hk). exact Hseen0.
Qed.

Lemma lower_seen_state_exit_not_unique : forall i l c seen,
  lower_seen_state i i l c seen -> seen <> 0 ->
  exists k, 0 <= k < i /\ lower (Znth k l 0) = c.
Proof.
  intros i l c seen Hstate Hnz.
  unfold lower_seen_state in Hstate. destruct Hstate as [Hseen01 [Hc [Hseen1 Hseen0]]].
  assert (seen = 1) by (destruct Hseen01; auto; exfalso; auto). subst. apply Hseen1. reflexivity.
Qed.

Lemma mem_zb_distinct_lower_prefix_unique : forall i l c,
  0 <= i < Zlength l -> c = lower (Znth i l 0) ->
  lower_seen_state i i l c 0 ->
  mem_zb c (distinct_lower_prefix i l) = false.
Proof.
  intros. apply mem_zb_not_In. unfold distinct_lower_prefix.
  apply collect_lower_not_in;
    [ intros Hin; destruct Hin
    | intros k Hk Heq;
      assert (Hk_l : 0 <= k < i) by (rewrite Zlength_sublist in Hk; pose proof (Zlength_nonneg l); lia);
      assert (Hneq : lower (Znth k l 0) <> c) by (apply (lower_seen_state_exit_unique i l c H1 k Hk_l));
      assert (Heq_l : lower (Znth k l 0) = c) by (rewrite Znth_sublist_lt in Heq by lia; rewrite Z.add_0_l in Heq; exact Heq);
      contradiction ].
Qed.

Lemma mem_zb_distinct_lower_prefix_not_unique : forall i l c seen,
  0 <= i < Zlength l -> c = lower (Znth i l 0) ->
  lower_seen_state i i l c seen -> seen <> 0 ->
  mem_zb c (distinct_lower_prefix i l) = true.
Proof.
  intros. apply mem_zb_In. unfold distinct_lower_prefix. rewrite collect_lower_in.
  right. apply lower_seen_state_exit_not_unique with (seen := seen) in H1 as [k [Hk Hx]]; auto.
  exists k. split.
  - rewrite Zlength_sublist; pose proof (Zlength_nonneg l); lia.
  - rewrite Znth_sublist_lt by lia. rewrite Z.add_0_l. symmetry. exact Hx.
Qed.

(* Helper lemmas about Znth and app *)

Lemma Znth_app_l_0 : forall i l,
  0 <= i < Zlength l -> Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros. unfold Znth. rewrite app_nth1; [| rewrite Zlength_correct in H; lia].
  reflexivity.
Qed.

(* Helper lemmas connecting lower on Znth app and Znth l *)

Lemma lower_Znth_app : forall i l,
  0 <= i < Zlength l -> lower (Znth i (app l (cons 0 nil)) 0) = lower (Znth i l 0).
Proof.
  intros. rewrite Znth_app_l_0 by lia. reflexivity.
Qed.

(* Helper lemmas about lower function and C case analysis *)

Lemma lower_uppercase : forall c,
  65 <= c <= 90 -> lower c = c + 32.
Proof.
  intros. unfold lower, is_upper_zb.
  assert (Hup : Z.leb 65 c = true) by (apply Z.leb_le; lia).
  assert (Hup2 : Z.leb c 90 = true) by (apply Z.leb_le; lia).
  rewrite Hup, Hup2. reflexivity.
Qed.

Lemma lower_not_uppercase : forall c,
  c < 65 \/ c > 90 -> lower c = c.
Proof.
  intros. unfold lower, is_upper_zb.
  destruct H.
  - assert (Hup : Z.leb 65 c = false) by (apply Z.leb_gt; lia).
    rewrite Hup. reflexivity.
  - assert (Hup2 : Z.leb c 90 = false) by (apply Z.leb_gt; lia).
    rewrite Hup2. rewrite andb_false_r. reflexivity.
Qed.

(* Now the witness proofs *)

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 :
  p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - rewrite H.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&( "n") # Int |-> len)).
  - split_pures.
    + dump_pre_spatial. rewrite H3. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite count_distinct_lower_upto_0. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. intros k Hk. apply H0. exact Hk.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 :
  p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in H, H0 by lia.
      rewrite Znth_app_l_0 by lia. symmetry. apply lower_uppercase. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in * by lia.
      rewrite <- lower_uppercase by lia.
      apply lower_seen_state_0; [rewrite <- H2; lia | reflexivity].
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 :
  p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in H by lia.
      rewrite Znth_app_l_0 by lia. symmetry. apply lower_not_uppercase. left. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in * by lia.
      apply lower_seen_state_0; [rewrite <- H1; lia | symmetry; apply lower_not_uppercase; left; lia].
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 :
  p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in H by lia.
      rewrite Znth_app_l_0 by lia. symmetry. apply lower_not_uppercase. right. lia.
    + dump_pre_spatial.
      rewrite Znth_app_l_0 in * by lia.
      apply lower_seen_state_0; [rewrite <- H2; lia | symmetry; apply lower_not_uppercase; right; lia].
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 :
  p016_count_distinct_characters_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      apply lower_seen_state_step_seen with (j := j) (seen := seen);
        [rewrite <- H3; lia | exact H11 | ].
      rewrite Znth_app_l_0 in H, H0, H1 by lia.
      rewrite <- lower_uppercase in H by lia.
      exact H.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 :
  p016_count_distinct_characters_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      apply lower_seen_state_step_seen with (j := j) (seen := seen);
        [rewrite <- H2; lia | exact H10 | ].
      rewrite Znth_app_l_0 in H, H0 by lia.
      assert (Hlower : lower (Znth j l 0) = Znth j l 0) by (apply lower_not_uppercase; left; lia).
      rewrite Hlower. exact H.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 :
  p016_count_distinct_characters_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      apply lower_seen_state_step_seen with (j := j) (seen := seen);
        [rewrite <- H3; lia | exact H11 | ].
      rewrite Znth_app_l_0 in H, H0 by lia.
      assert (Hlower : lower (Znth j l 0) = Znth j l 0) by (apply lower_not_uppercase; right; lia).
      rewrite Hlower. exact H.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_4 :
  p016_count_distinct_characters_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      apply lower_seen_state_step_unseen with (j := j) (seen := seen);
        [rewrite <- H3; lia | exact H11 | ].
      rewrite Znth_app_l_0 in H, H0 by lia.
      assert (Hlower : lower (Znth j l 0) = Znth j l 0) by (apply lower_not_uppercase; right; lia).
      rewrite Hlower. exact H.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_5 :
  p016_count_distinct_characters_entail_wit_3_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      apply lower_seen_state_step_unseen with (j := j) (seen := seen);
        [rewrite <- H2; lia | exact H10 | ].
      rewrite Znth_app_l_0 in H, H0 by lia.
      assert (Hlower : lower (Znth j l 0) = Znth j l 0) by (apply lower_not_uppercase; left; lia).
      rewrite Hlower. exact H.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_6 :
  p016_count_distinct_characters_entail_wit_3_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      apply lower_seen_state_step_unseen with (j := j) (seen := seen);
        [rewrite <- H3; lia | exact H11 | ].
      rewrite Znth_app_l_0 in H, H0, H1 by lia.
      rewrite <- lower_uppercase in H by lia.
      exact H.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 :
  p016_count_distinct_characters_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite count_distinct_lower_upto_S by lia.
      rewrite <- H8.
      assert (Hmem : mem_zb c (distinct_lower_prefix i l) = false).
      { apply mem_zb_distinct_lower_prefix_unique;
          [rewrite <- H1; lia | exact H8 | replace j with i in H9 by lia; subst seen; exact H9]. }
      rewrite Hmem. rewrite H10. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 :
  p016_count_distinct_characters_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (seen = 1).
      { unfold lower_seen_state in H9. tauto. }
      subst seen.
      rewrite count_distinct_lower_upto_S by lia.
      rewrite <- H8.
      assert (Hmem : mem_zb c (distinct_lower_prefix i l) = true).
      { apply mem_zb_distinct_lower_prefix_not_unique with (seen := 1);
          [rewrite <- H1; lia | exact H8 | replace j with i in H9 by lia; exact H9 | lia]. }
      rewrite Hmem. rewrite H10. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 :
  p016_count_distinct_characters_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      unfold problem_16_spec.
      assert (i = len) by lia. subst i.
      rewrite H5.
      rewrite <- count_distinct_lower_upto_full.
      rewrite H0. reflexivity.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p016_count_distinct_characters_safety_wit_25 :
  p016_count_distinct_characters_safety_wit_25.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hcount : count <= i).
    { rewrite H10. apply count_distinct_lower_upto_le_i; lia. }
    assert (Hi : i <= len) by lia.
    assert (Hlen : len + 1 <= INT_MAX).
    { lia. }
    lia.
  - dump_pre_spatial.
    assert (Hcount : 0 <= count).
    { rewrite H10. apply count_distinct_lower_upto_nonneg; lia. }
    lia.
Qed.
