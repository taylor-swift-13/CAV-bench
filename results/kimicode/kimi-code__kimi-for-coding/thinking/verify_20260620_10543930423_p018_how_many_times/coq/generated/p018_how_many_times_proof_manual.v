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
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.CAV.verify_20260620_10543930423_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p018_how_many_times.
Require Import string_bridge.
Local Open Scope sac.

(** Helper lemmas about the spec functions *)

Local Lemma count_matches_upto_nonneg : forall (i : Z) (l sub : list Z),
  0 <= i -> 0 <= count_matches_upto i l sub.
Proof.
  intros.
  induction (Z.to_nat i) as [|n IHn] eqn:Heq in i, H, l, sub |- *.
  - replace i with 0.
    + unfold count_matches_upto. simpl. lia.
    + symmetry. apply Z2Nat.inj with (m := 0); lia.
  - replace i with (Z.of_nat (S n)).
    + unfold count_matches_upto. rewrite (Nat2Z.id (S n)). simpl.
      specialize (IHn (Z.of_nat n) l sub (Zle_0_nat n) (Nat2Z.id n)).
      unfold count_matches_upto in IHn. rewrite (Nat2Z.id n) in IHn.
      destruct (match_at_zb (Z.of_nat n) l sub) eqn:E; simpl; lia.
    + rewrite <- (Z2Nat.id i) by lia. rewrite Heq. reflexivity.
Qed.

Local Lemma count_matches_upto_le_i : forall (i : Z) (l sub : list Z),
  0 <= i -> count_matches_upto i l sub <= i.
Proof.
  intros.
  unfold count_matches_upto.
  induction (Z.to_nat i) as [|n IHn] eqn:Heq in i, H, l, sub |- *.
  - simpl. lia.
  - simpl.
    assert (i = Z.of_nat (S n)).
    { rewrite <- (Z2Nat.id i); [rewrite Heq; reflexivity | lia]. }
    rewrite H0. rewrite Nat2Z.inj_succ.
    specialize (IHn (Z.of_nat n) l sub (Zle_0_nat n) (Nat2Z.id n)).
    change (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1).
    destruct (match_at_zb (Z.of_nat n) l sub) eqn:E; simpl; lia.
Qed.

Local Lemma count_matches_upto_S : forall (i : Z) (l sub : list Z),
  0 <= i ->
  count_matches_upto (i + 1) l sub =
  count_matches_upto i l sub + (if match_at_zb i l sub then 1 else 0).
Proof.
  intros.
  unfold count_matches_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  - simpl. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. reflexivity.
Qed.

Local Lemma list_eq_zb_eq : forall (l1 l2 : list Z),
  list_eq_zb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; destruct l2 as [|b l2]; simpl.
  - split; auto.
  - split; intros H; [congruence | inversion H].
  - split; intros H; [congruence | inversion H].
  - rewrite andb_true_iff, Z.eqb_eq.
    rewrite IH.
    split.
    + intros [H1 H2]. subst. reflexivity.
    + intros H. inversion H. split; auto.
Qed.

Local Lemma match_at_zb_true_iff : forall (i : Z) (l sub : list Z),
  0 <= i -> 0 < Zlength sub -> i + Zlength sub <= Zlength l ->
  (match_at_zb i l sub = true <->
   (forall k, 0 <= k < Zlength sub -> Znth (i + k) l 0 = Znth k sub 0)).
Proof.
  intros i l sub Hi Hpos Hlen.
  unfold match_at_zb.
  rewrite !andb_true_iff, !Z.ltb_lt, !Z.leb_le.
  split.
  - intros [H1 H2] k Hk.
    apply list_eq_zb_eq in H2.
    assert (Zlength (sublist i (i + Zlength sub) l) = Zlength sub).
    { rewrite Zlength_sublist; lia. }
    rewrite <- H2.
    rewrite Znth_sublist by lia.
    f_equal; lia.
  - intros Hmatch.
    split; [lia |].
    apply list_eq_zb_eq.
    apply list_eq_ext with (d := 0).
    + rewrite Zlength_sublist by lia.
      split; [lia |].
      intros k Hk.
      rewrite Znth_sublist by lia.
      rewrite <- Hmatch; [| lia].
      f_equal; lia.
Qed.

Local Lemma match_at_zb_false_long : forall (i : Z) (l sub : list Z),
  i + Zlength sub > Zlength l -> match_at_zb i l sub = false.
Proof.
  intros.
  unfold match_at_zb.
  rewrite !andb_false_iff.
  left; right.
  rewrite Z.leb_nle.
  lia.
Qed.

Local Lemma match_at_zb_false_empty : forall (i : Z) (l sub : list Z),
  Zlength sub = 0 -> match_at_zb i l sub = false.
Proof.
  intros.
  unfold match_at_zb.
  rewrite H.
  simpl.
  reflexivity.
Qed.

Local Lemma match_progress_match_at_zb : forall (i j ok : Z) (l sub : list Z) (n : Z),
  0 <= i -> 0 < j -> i + j <= n -> j = Zlength sub -> Zlength l = n ->
  match_progress i j ok l sub ->
  (ok = 1 -> match_at_zb i l sub = true) /\
  (ok = 0 -> match_at_zb i l sub = false).
Proof.
  intros. subst j n.
  unfold match_progress, match_prefix, mismatch_prefix in H4.
  split.
  - intros Hok. subst ok.
    apply match_at_zb_true_iff; auto.
    intros k Hk. apply H4; auto.
  - intros Hok. subst ok.
    destruct H4 as [_ Hm].
    specialize (Hm eq_refl).
    destruct Hm as [k [Hk Hne]].
    assert (match_at_zb i l sub <> true).
    { intro Hbad.
      assert (Hbad' : forall k0, 0 <= k0 < Zlength sub -> Znth (i + k0) l 0 = Znth k0 sub 0).
      { apply (proj1 (match_at_zb_true_iff i l sub H H0 H1) Hbad). }
      specialize (Hbad' k Hk). congruence. }
    destruct (match_at_zb i l sub) eqn:E; auto.
    congruence.
Qed.

Local Lemma count_matches_upto_eq_extension : forall (i n : Z) (l sub : list Z),
  Zlength l = n -> 0 <= i <= n ->
  (forall k, i <= k < n -> k + Zlength sub > n) ->
  count_matches_upto i l sub = count_matches_upto n l sub.
Proof.
  intros i n l sub Hlen Hi Hgt.
  remember (Z.to_nat (n - i)) as d eqn:Heq.
  revert i n l sub Hlen Hi Hgt Heq.
  induction d as [|d' IH]; intros.
  - assert (n - i = 0).
    { apply Z2Nat.inj with (m := 0); try lia. }
    assert (n = i) by lia. subst. reflexivity.
  - assert (Hi_lt : i < n).
    { destruct (Z.eq_dec i n).
      - subst. rewrite Z.sub_diag in Heq. simpl in Heq. discriminate.
      - lia. }
    assert (Hstep: count_matches_upto (i + 1) l sub =
                   count_matches_upto i l sub +
                   (if match_at_zb i l sub then 1 else 0)).
    { apply count_matches_upto_S. lia. }
    assert (Hfalse: match_at_zb i l sub = false).
    { apply match_at_zb_false_long.
      assert (Hi_gt : i + Zlength sub > n) by (apply Hgt; lia).
      rewrite Hlen. exact Hi_gt. }
    rewrite Hfalse in Hstep. simpl in Hstep.
    assert (Hi1: count_matches_upto i l sub = count_matches_upto (i + 1) l sub) by lia.
    rewrite Hi1.
    assert (Heq' : Z.to_nat (n - (i + 1)) = d').
    { replace (n - (i + 1)) with (Z.pred (n - i)) by lia.
      rewrite Z2Nat.inj_pred by lia.
      rewrite <- Heq. reflexivity. }
    apply IH; auto.
    + lia.
    + intros k Hk. apply Hgt. lia.
Qed.

Local Lemma count_matches_upto_zero : forall (n : Z) (l sub : list Z),
  0 <= n ->
  (forall k, 0 <= k < n -> match_at_zb k l sub = false) ->
  count_matches_upto n l sub = 0.
Proof.
  intros n l sub Hn Hfalse.
  unfold count_matches_upto.
  induction (Z.to_nat n) as [|N IHN] eqn:Heq in n, Hn, l, sub, Hfalse |- *.
  - simpl. reflexivity.
  - assert (Hn' : n = Z.of_nat (S N)).
    { rewrite <- (Z2Nat.id n) by lia. rewrite Heq. reflexivity. }
    simpl.
    assert (Hfalse' : forall k, 0 <= k < Z.of_nat N -> match_at_zb k l sub = false).
    { intros k Hk. apply Hfalse. lia. }
    assert (Heq' : Z.to_nat (Z.of_nat N) = N) by apply Nat2Z.id.
    rewrite (IHN (Z.of_nat N) l sub (Zle_0_nat N) Hfalse' Heq').
    rewrite Hfalse; [| lia].
    simpl. lia.
Qed.

(** Manual VC proofs *)

Lemma proof_of_p018_how_many_times_safety_wit_29 : p018_how_many_times_safety_wit_29.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (count_matches_upto i l sub <= i) by (apply count_matches_upto_le_i; lia).
    assert (i <= n) by lia.
    assert (out <= n) by lia.
    assert (n < INT_MAX) by assumption.
    lia.
  - dump_pre_spatial.
    assert (0 <= out).
    { match goal with H : out = _ |- _ => rewrite H; apply count_matches_upto_nonneg; lia end. }
    assert (INT_MIN <= 0) by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_safety_wit_30 : p018_how_many_times_safety_wit_30.
Proof.
  unfold p018_how_many_times_safety_wit_30.
  intros.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  subst retval retval_2.
  cancel.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_1 : p018_how_many_times_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix.
  split; intros; try lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_2 : p018_how_many_times_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix.
  split; intros; try lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  entailer!.
  + unfold match_progress, mismatch_prefix.
    split; intros; try lia.
    exists j.
    split; [lia |].
    rewrite app_Znth1 in H; try lia.
    rewrite app_Znth1 with (l := sub) (l' := cons 0 nil) in H; try lia.
    exact H.
  + lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  Left.
  entailer!.
  + unfold match_progress, mismatch_prefix.
    split; intros; try lia.
    exists j.
    split; [lia |].
    rewrite app_Znth1 in H; try lia.
    rewrite app_Znth1 with (l := sub) (l' := cons 0 nil) in H; try lia.
    exact H.
  + lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try reflexivity; try lia.
    unfold match_progress, match_prefix in *.
    destruct H7 as [Hok Hmp].
    split; [lia |].
    intros k Hk.
    destruct (Z.lt_eq_dec k j).
    + apply Hmp; lia.
    + subst k.
      rewrite app_Znth1; try lia.
      rewrite app_Znth1 with (l' := cons 0 nil); try lia.
      rewrite app_Znth1 with (l := sub) (l' := cons 0 nil); try lia.
      auto.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try reflexivity; try lia.
    unfold match_progress, mismatch_prefix in *.
    destruct H7 as [_ Hmm].
    split; [lia |].
    destruct Hmm as [k [Hk Hne]]; [reflexivity |].
    exists k. split; [lia |].
    auto.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try reflexivity; try lia.
    assert (match_at_zb i l sub = true).
    { eapply match_progress_match_at_zb; eauto; lia. }
    rewrite (count_matches_upto_S i l sub) by lia.
    rewrite H0.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try reflexivity; try lia.
    assert (match_at_zb i l sub = false).
    { eapply match_progress_match_at_zb; eauto; lia. }
    rewrite (count_matches_upto_S i l sub) by lia.
    rewrite H0.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    assert (i = n - m + 1) by lia.
    subst i.
    unfold problem_18_spec.
    apply count_matches_upto_eq_extension; auto; try lia.
    intros k Hk.
    assert (k + m > n) by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    assert (i = n - m + 1) by lia.
    subst i.
    unfold problem_18_spec.
    apply count_matches_upto_eq_extension; auto; try lia.
    intros k Hk.
    assert (k + m > n) by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    unfold problem_18_spec.
    apply count_matches_upto_zero; auto.
    intros k Hk.
    apply match_at_zb_false_long.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    unfold problem_18_spec.
    apply count_matches_upto_zero; auto.
    intros k Hk.
    apply match_at_zb_false_empty.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_5 : p018_how_many_times_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    unfold problem_18_spec, count_matches_upto.
    simpl. reflexivity.
Qed.
