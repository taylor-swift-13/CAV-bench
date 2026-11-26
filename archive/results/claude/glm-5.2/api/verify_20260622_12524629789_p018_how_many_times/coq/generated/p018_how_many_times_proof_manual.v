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
From SimpleC.EE.CAV.verify_20260622_12524629789_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p018_how_many_times.
Require Import string_bridge.
Local Open Scope sac.

(* ------------- Helper lemmas about count_matches_upto ------------- *)

(* count_matches_upto on negative or zero index is 0. *)
Lemma count_matches_upto_0 :
  forall (l sub : list Z), count_matches_upto 0 l sub = 0.
Proof.
  intros. unfold count_matches_upto. simpl. reflexivity.
Qed.

Lemma count_matches_upto_neg :
  forall (i : Z) (l sub : list Z),
    i <= 0 -> count_matches_upto i l sub = 0.
Proof.
  intros. unfold count_matches_upto.
  destruct (Z.to_nat i) eqn:Hk.
  - simpl. reflexivity.
  - assert (Z.to_nat i = 0%nat) by lia. rewrite H0 in Hk. discriminate.
Qed.

(* Step lemma: count_matches_upto (i+1) = count_matches_upto i + (1 if matches else 0). *)
Lemma count_matches_upto_step :
  forall (i : Z) (l sub : list Z),
    0 <= i ->
    count_matches_upto (i + 1) l sub
      = count_matches_upto i l sub
        + (if match_at_zb i l sub then 1 else 0).
Proof.
  intros i l sub Hi.
  unfold count_matches_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  2: { rewrite Z2Nat.inj_add by lia. simpl. lia. }
  simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

(* Decomposition for the index inside l when [i+j < n = Zlength l]:
   Znth (i+j) (l ++ 0::nil) 0 = Znth (i+j) l 0. *)
Lemma Znth_app_inside :
  forall (l : list Z) (k : Z),
    0 <= k < Zlength l ->
    Znth k (l ++ 0 :: nil) 0 = Znth k l 0.
Proof.
  intros. apply app_Znth1. lia.
Qed.

(* Helper lemma about list_eq_zb. *)
Lemma list_eq_zb_eq : forall (l1 l2 : list Z),
  list_eq_zb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [| x xs IH]; intros l2 H.
  - destruct l2; simpl in H; [reflexivity | discriminate].
  - destruct l2 as [| y ys]; simpl in H; [discriminate|].
    rewrite andb_true_iff in H. destruct H as [Hxy Htail].
    apply Z.eqb_eq in Hxy. subst y.
    f_equal. apply IH. exact Htail.
Qed.

Lemma list_eq_zb_refl : forall (l : list Z),
  list_eq_zb l l = true.
Proof.
  induction l as [|x xs IH]; simpl.
  - reflexivity.
  - rewrite IH, andb_true_r. apply Z.eqb_refl.
Qed.

(* match_at_zb i l sub is true exactly when sub matches at position i,
   given Zlength sub = m, Zlength l = n, i + m <= n. *)
Lemma match_at_zb_true_iff :
  forall (i : Z) (l sub : list Z),
    0 <= i ->
    0 < Zlength sub ->
    i + Zlength sub <= Zlength l ->
    match_at_zb i l sub = true <->
    (forall k, 0 <= k < Zlength sub ->
       Znth (i + k) l 0 = Znth k sub 0).
Proof.
  intros i l sub Hi Hm Him.
  unfold match_at_zb.
  rewrite !andb_true_iff.
  split.
  - intros [[_ _] Heq].
    intros k Hk.
    apply list_eq_zb_eq in Heq.
    rewrite <- Heq.
    rewrite Znth_sublist_lt by lia.
    f_equal. lia.
  - intros Hpw.
    repeat split.
    + apply Z.ltb_lt. lia.
    + apply Z.leb_le. lia.
    + assert (Hlist : sublist i (i + Zlength sub) l = sub).
      { apply (list_eq_ext _ _ 0).
        split.
        - rewrite Zlength_sublist by lia. lia.
        - intros k Hk.
          rewrite Zlength_sublist in Hk by lia.
          rewrite Znth_sublist_lt by lia.
          rewrite <- (Hpw k) by lia.
          f_equal. lia.
      }
      rewrite Hlist. apply list_eq_zb_refl.
Qed.

Lemma match_at_zb_false_iff :
  forall (i : Z) (l sub : list Z),
    0 <= i ->
    0 < Zlength sub ->
    i + Zlength sub <= Zlength l ->
    match_at_zb i l sub = false <->
    (exists k, 0 <= k < Zlength sub /\
       Znth (i + k) l 0 <> Znth k sub 0).
Proof.
  intros i l sub Hi Hm Him.
  split.
  - intros Hfalse.
    destruct (Classical_Prop.classic
              (forall k, 0 <= k < Zlength sub -> Znth (i + k) l 0 = Znth k sub 0)) as [Hall | Hne].
    + rewrite (proj2 (match_at_zb_true_iff i l sub Hi Hm Him) Hall) in Hfalse. discriminate.
    + apply Classical_Pred_Type.not_all_ex_not in Hne.
      destruct Hne as [k Hk].
      exists k. split.
      * destruct (Z_le_dec 0 k); destruct (Z_lt_dec k (Zlength sub)).
        -- lia.
        -- exfalso. apply Hk. intros. lia.
        -- exfalso. apply Hk. intros. lia.
        -- exfalso. apply Hk. intros. lia.
      * intros Heq. apply Hk. intros _. exact Heq.
  - intros [k [Hk Hne]].
    destruct (match_at_zb i l sub) eqn:Hb; [|reflexivity].
    rewrite (match_at_zb_true_iff i l sub Hi Hm Him) in Hb.
    specialize (Hb k Hk). contradiction.
Qed.

(* From match_prefix at j = m we get match_at_zb i l sub = true. *)
Lemma match_prefix_full_implies_match_at_zb :
  forall (i : Z) (l sub : list Z),
    0 <= i ->
    0 < Zlength sub ->
    i + Zlength sub <= Zlength l ->
    match_prefix i (Zlength sub) l sub ->
    match_at_zb i l sub = true.
Proof.
  intros i l sub Hi Hm Him Hmp.
  apply match_at_zb_true_iff; auto.
  intros k Hk. apply Hmp. exact Hk.
Qed.

Lemma mismatch_prefix_implies_match_at_zb_false :
  forall (i j : Z) (l sub : list Z),
    0 <= i ->
    0 < Zlength sub ->
    i + Zlength sub <= Zlength l ->
    0 <= j <= Zlength sub ->
    mismatch_prefix i j l sub ->
    match_at_zb i l sub = false.
Proof.
  intros i j l sub Hi Hm Him Hj [k [Hk Hne]].
  apply match_at_zb_false_iff; auto.
  exists k. split; [lia | exact Hne].
Qed.

(* spec equals count_matches_upto when we exceed n - m *)
Lemma count_matches_upto_stable :
  forall (i : Z) (l sub : list Z),
    0 < Zlength sub ->
    i + Zlength sub > Zlength l ->
    forall (k : Z), 0 <= k ->
      i <= k ->
      count_matches_upto k l sub = count_matches_upto i l sub.
Proof.
  intros i l sub Hm Hi k Hk0 Hk.
  unfold count_matches_upto.
  remember (Z.to_nat k - Z.to_nat i)%nat as d.
  assert (Z.to_nat k = (Z.to_nat i + d)%nat) by lia.
  rewrite H. clear H Heqd Hk.
  induction d.
  - rewrite Nat.add_0_r. reflexivity.
  - replace (Z.to_nat i + S d)%nat with (S (Z.to_nat i + d)) by lia.
    simpl.
    rewrite IHd.
    assert (match_at_zb (Z.of_nat (Z.to_nat i + d)) l sub = false).
    { unfold match_at_zb.
      assert (Z.of_nat (Z.to_nat i + d) + Zlength sub > Zlength l).
      { assert (Z.of_nat (Z.to_nat i + d) >= i) by lia. lia. }
      rewrite (proj2 (Z.leb_gt _ _)) by lia.
      rewrite andb_false_r. reflexivity.
    }
    rewrite H. lia.
Qed.

(* ---------------- Witness proofs ---------------- *)

Lemma proof_of_p018_how_many_times_safety_wit_26 : p018_how_many_times_safety_wit_26.
Proof.
  pre_process.
  (* We need to show out + 1 <= INT_MAX. *)
  (* out = count_matches_upto i l sub, and count_matches_upto i <= i. *)
  assert (Hbound : forall k l sub, 0 <= k -> count_matches_upto k l sub <= k).
  { intros k ll ssub Hk. unfold count_matches_upto.
    remember (Z.to_nat k) as n eqn:Hn.
    assert (Z.of_nat n <= k) by (subst; lia).
    clear Hn Hk. revert H.
    induction n; intros.
    - simpl. lia.
    - simpl.
      replace (Z.of_nat (S n)) with (Z.of_nat n + 1) in * by lia.
      destruct (match_at_zb (Z.of_nat n) ll ssub).
      + assert (count_matches_upto_nat n ll ssub <= Z.of_nat n) by (apply IHn; lia). lia.
      + assert (count_matches_upto_nat n ll ssub <= Z.of_nat n) by (apply IHn; lia). lia.
  }
  assert (Hk : count_matches_upto i l sub <= i) by (apply Hbound; lia).
  unfold INT_MAX in *.
  unfold INT_MIN in *.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite count_matches_upto_0. reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* match_progress i 0 1 l sub *)
      unfold match_progress.
      split.
      * intros _. unfold match_prefix. intros k Hk. lia.
      * intros Hcon. discriminate.
Qed.

(* In entail_wit_3_1: mismatch case, ok input 0, ok output 0; pick left branch. *)
Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* match_progress i (j+1) 0 l sub : mismatch_prefix *)
      unfold match_progress.
      split.
      * intros Hcon. discriminate.
      * intros _. unfold mismatch_prefix.
        (* We have a mismatch at position j (since match_progress i j 0 l sub means mismatch_prefix). *)
        unfold match_progress in H0.
        destruct H0 as [_ Hmis]. specialize (Hmis eq_refl).
        unfold mismatch_prefix in Hmis.
        destruct Hmis as [k [Hk Hne]].
        exists k. split; [lia | exact Hne].
Qed.

(* entail_wit_3_2: mismatch, ok input 1, ok output 0; pick left branch (0 = 0). *)
Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* match_progress i (j+1) 0 l sub *)
      unfold match_progress.
      split.
      * intros Hcon. discriminate.
      * intros _. unfold mismatch_prefix.
        exists j. split; [lia|].
        (* Use the fact Znth (i+j) (l ++ 0::nil) 0 <> Znth j (sub ++ 0::nil) 0. *)
        rewrite Znth_app_inside in H by lia.
        rewrite Znth_app_inside in H by lia.
        exact H.
Qed.

(* entail_wit_3_3: match case (Znth eq), ok input 1, ok output 1; pick right branch (ok = 1). *)
Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* match_progress i (j+1) ok l sub with ok=1 -> match_prefix i (j+1) l sub *)
      unfold match_progress.
      split.
      * intros Hok. subst ok.
        unfold match_prefix.
        intros k Hk.
        destruct (Z.eq_dec k j) as [Heq | Hne].
        -- subst k. 
           rewrite Znth_app_inside in H by lia.
           rewrite Znth_app_inside in H by lia. exact H.
        -- assert (Hk' : 0 <= k < j) by lia.
           unfold match_progress in H0.
           destruct H0 as [Hmp _]. specialize (Hmp eq_refl).
           unfold match_prefix in Hmp.
           apply Hmp. exact Hk'.
      * intros Hcon. lia.
Qed.

(* entail_wit_3_4: match case, ok input 0, ok output 0; pick left branch. *)
Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* match_progress i (j+1) 0 l sub: preserve mismatch from earlier *)
      unfold match_progress.
      split.
      * intros Hcon. discriminate.
      * intros _.
        unfold match_progress in H0.
        destruct H0 as [_ Hmis]. specialize (Hmis eq_refl).
        unfold mismatch_prefix in *.
        destruct Hmis as [k [Hk Hne]].
        exists k. split; [lia | exact Hne].
Qed.

(* entail_wit_4_1: end of inner loop, ok=1 case; out += 1 in outer loop body. *)
Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* (out + 1) = count_matches_upto (i+1) l sub *)
      assert (Hj : j = m) by lia. subst j.
      (* match_progress i m 1 l sub -> match_prefix i m l sub *)
      unfold match_progress in H0.
      destruct H0 as [Hmp _]. specialize (Hmp eq_refl).
      assert (Hmatch : match_at_zb i l sub = true).
      { apply match_prefix_full_implies_match_at_zb; try lia.
        unfold match_prefix in Hmp.
        unfold match_prefix.
        intros k Hk.
        specialize (Hmp k Hk).
        rewrite Znth_app_inside in Hmp by lia.
        rewrite Znth_app_inside in Hmp by lia.
        exact Hmp.
      }
      rewrite count_matches_upto_step by lia.
      rewrite Hmatch. lia.
Qed.

(* entail_wit_4_2: end of inner loop, ok != 1 case. Show out = count_matches_upto (i+1) l sub. *)
Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* out = count_matches_upto (i+1) l sub. ok = 0 here, so mismatch_prefix i j l sub. *)
      assert (Hj : j = m) by lia. subst j.
      unfold match_progress in H0.
      destruct H0 as [_ Hmis]. specialize (Hmis eq_refl).
      assert (Hmatch : match_at_zb i l sub = false).
      { eapply mismatch_prefix_implies_match_at_zb_false with (j := m); try lia.
        unfold mismatch_prefix in *.
        destruct Hmis as [k [Hk Hne]].
        exists k. split; [lia|].
        rewrite Znth_app_inside in Hne by lia.
        rewrite Znth_app_inside in Hne by lia.
        exact Hne.
      }
      rewrite count_matches_upto_step by lia.
      rewrite Hmatch. lia.
Qed.

(* return_wit_1: termination of outer loop, i > n - m. Show problem_18_spec l sub out. *)
Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* problem_18_spec l sub out, i.e. out = count_matches_upto (Zlength l) l sub. *)
      unfold problem_18_spec.
      (* We have out = count_matches_upto i l sub, and from i > n - m and i <= (n - m + 1), we have i = n - m + 1.
         Use the stable lemma to show count_matches_upto i l sub = count_matches_upto (Zlength l) l sub. *)
      assert (Hi : i = (Zlength l) - (Zlength sub) + 1) by lia.
      rewrite H10.
      symmetry.
      apply count_matches_upto_stable with (i := i); try lia.
Qed.

(* return_wit_2,3,4: early returns. *)
(* return_wit_2: m > n case. spec value 0. *)
Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* problem_18_spec l sub 0: i.e. 0 = count_matches_upto (Zlength l) l sub. m > n case. *)
      unfold problem_18_spec.
      symmetry.
      (* If m > n then m > Zlength l, so match_at_zb i l sub is always false:
         either Zlength sub > 0 is true, but i + Zlength sub > Zlength l for all i >= 0.
         Actually for i = 0: 0 + m > n = Zlength l, so match_at_zb fails. *)
      (* count_matches_upto k l sub = 0 for all k. Use the stable lemma with i = 0. *)
      assert (count_matches_upto (Zlength l) l sub = count_matches_upto 0 l sub).
      { apply count_matches_upto_stable; try lia. apply Zlength_nonneg. }
      rewrite H. apply count_matches_upto_0.
Qed.

(* return_wit_3: m = 0. *)
Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + (* problem_18_spec l sub 0 with m = 0. *)
      unfold problem_18_spec.
      assert (Hsub : Zlength sub = 0) by lia.
      (* count_matches_upto k l sub = 0 because match_at_zb requires Zlength sub > 0. *)
      assert (Hcount : forall k, count_matches_upto k l sub = 0).
      { intros k. unfold count_matches_upto.
        induction (Z.to_nat k); simpl.
        - reflexivity.
        - rewrite IHn.
          unfold match_at_zb. rewrite Hsub.
          rewrite andb_false_l, andb_false_l. simpl. reflexivity.
      }
      symmetry. apply Hcount.
Qed.

(* return_wit_4: n = 0. *)
Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_18_spec.
      (* n = 0 means Zlength l = 0; so count_matches_upto 0 l sub = 0. *)
      assert (HnZ : Zlength l = 0) by lia.
      rewrite HnZ.
      symmetry. apply count_matches_upto_0.
Qed.
