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
From SimpleC.EE.CAV.verify_20260712_01283911648_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.
Local Open Scope Z_scope.

(* ======================================================================= *)
(* Helper lemmas about count_matches_upto / match_at_zb / match_progress.   *)
(* These are ordinary, fully-proved facts about the (frozen) specification  *)
(* predicates in p018_how_many_times.v; no Admitted / Axiom is used.        *)
(* ======================================================================= *)

Lemma list_eq_zb_iff : forall l1 l2 : list Z, list_eq_zb l1 l2 = true <-> l1 = l2.
Proof.
  induction l1 as [|x xs IH]; intros [|y ys]; simpl.
  - split; reflexivity.
  - split; intro H; discriminate.
  - split; intro H; discriminate.
  - split; intro H.
    + apply andb_true_iff in H. destruct H as [Hxy Hxs].
      apply Z.eqb_eq in Hxy. apply IH in Hxs. subst. reflexivity.
    + inversion H. subst.
      apply andb_true_iff. split; [apply Z.eqb_refl | apply IH; reflexivity].
Qed.

Lemma count0 : forall input substring, count_matches_upto 0 input substring = 0.
Proof. intros. unfold count_matches_upto. simpl. reflexivity. Qed.

Lemma count_step : forall i input substring, 0 <= i ->
  count_matches_upto (i+1) input substring
  = count_matches_upto i input substring
    + (if match_at_zb i input substring then 1 else 0).
Proof.
  intros i input substring Hi.
  unfold count_matches_upto.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)).
  2:{ rewrite Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat. lia. }
  cbn [count_matches_upto_nat].
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma Znth_sublist_shift :
  forall (i k : Z) (input substring : list Z),
    0 <= i -> 0 <= k < Zlength substring ->
    Znth k (sublist i (i + Zlength substring) input) 0 = Znth (i + k) input 0.
Proof.
  intros. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma match_at_zb_true :
  forall i input substring,
    0 <= i -> 0 < Zlength substring ->
    i + Zlength substring <= Zlength input ->
    (forall k, 0 <= k < Zlength substring -> Znth (i+k) input 0 = Znth k substring 0) ->
    match_at_zb i input substring = true.
Proof.
  intros i input substring Hi Hpos Hfit Hm.
  assert (Hsub : sublist i (i + Zlength substring) input = substring).
  { apply (proj2 (list_eq_ext _ _ 0)). split.
    - rewrite Zlength_sublist by lia. lia.
    - intros k Hk. rewrite Zlength_sublist in Hk by lia.
      rewrite Znth_sublist_shift by lia. apply Hm. lia. }
  unfold match_at_zb.
  apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply Z.ltb_lt. lia.
    + apply Z.leb_le. lia.
  - apply list_eq_zb_iff. exact Hsub.
Qed.

Lemma match_at_zb_false_mismatch :
  forall i input substring,
    0 <= i ->
    i + Zlength substring <= Zlength input ->
    (exists k, 0 <= k < Zlength substring /\ Znth (i+k) input 0 <> Znth k substring 0) ->
    match_at_zb i input substring = false.
Proof.
  intros i input substring Hi Hfit [k [Hk Hne]].
  unfold match_at_zb.
  assert (Hneq : list_eq_zb (sublist i (i + Zlength substring) input) substring = false).
  { destruct (list_eq_zb (sublist i (i + Zlength substring) input) substring) eqn:E; [| reflexivity].
    apply list_eq_zb_iff in E. exfalso. apply Hne.
    rewrite <- (Znth_sublist_shift i k input substring Hi Hk).
    rewrite E. reflexivity. }
  rewrite Hneq. rewrite andb_false_r. reflexivity.
Qed.

Lemma match_at_zb_empty :
  forall i input substring, Zlength substring = 0 -> match_at_zb i input substring = false.
Proof. intros. unfold match_at_zb. rewrite H. reflexivity. Qed.

Lemma match_at_zb_no_fit :
  forall i input substring, Zlength input < i + Zlength substring -> match_at_zb i input substring = false.
Proof.
  intros. unfold match_at_zb.
  replace (i + Zlength substring <=? Zlength input) with false.
  2:{ symmetry. apply Z.leb_gt. lia. }
  rewrite andb_false_r. rewrite andb_false_l. reflexivity.
Qed.

Lemma count_nat_all_false :
  forall fuel input substring,
    (forall f, (f < fuel)%nat -> match_at_zb (Z.of_nat f) input substring = false) ->
    count_matches_upto_nat fuel input substring = 0.
Proof.
  induction fuel as [|fuel' IH]; intros input substring Hall.
  - reflexivity.
  - cbn [count_matches_upto_nat].
    replace (if match_at_zb (Z.of_nat fuel') input substring then 1 else 0) with 0.
    2:{ rewrite (Hall fuel') by lia. reflexivity. }
    rewrite Z.add_0_r. apply IH. intros f Hf. apply Hall. lia.
Qed.

Lemma count_nat_stable :
  forall fuel2 fuel1 input substring,
    (fuel1 <= fuel2)%nat ->
    (forall f, (fuel1 <= f < fuel2)%nat -> match_at_zb (Z.of_nat f) input substring = false) ->
    count_matches_upto_nat fuel2 input substring = count_matches_upto_nat fuel1 input substring.
Proof.
  induction fuel2 as [|fuel2' IH]; intros fuel1 input substring Hle Hall.
  - assert (fuel1 = 0)%nat by lia. subst. reflexivity.
  - destruct (Nat.eq_dec fuel1 (S fuel2')) as [Heq | Hneq].
    + subst. reflexivity.
    + assert (Hle' : (fuel1 <= fuel2')%nat) by lia.
      cbn [count_matches_upto_nat].
      replace (if match_at_zb (Z.of_nat fuel2') input substring then 1 else 0) with 0.
      2:{ rewrite (Hall fuel2') by lia. reflexivity. }
      rewrite Z.add_0_r.
      apply (IH fuel1 input substring Hle'). intros f Hf. apply Hall. lia.
Qed.

Lemma count_upto_empty :
  forall n input substring, Zlength substring = 0 -> count_matches_upto n input substring = 0.
Proof.
  intros. unfold count_matches_upto. apply count_nat_all_false.
  intros f Hf. apply match_at_zb_empty. exact H.
Qed.

Lemma count_upto_no_fit :
  forall input substring, Zlength input < Zlength substring ->
    count_matches_upto (Zlength input) input substring = 0.
Proof.
  intros input substring Hgt. unfold count_matches_upto. apply count_nat_all_false.
  intros f Hf. apply match_at_zb_no_fit. lia.
Qed.

Lemma count_upto_stable :
  forall lo hi input substring,
    0 <= lo <= hi ->
    (forall k, lo <= k < hi -> match_at_zb k input substring = false) ->
    count_matches_upto hi input substring = count_matches_upto lo input substring.
Proof.
  intros lo hi input substring Hle Hall. unfold count_matches_upto.
  apply count_nat_stable.
  - lia.
  - intros f Hf. apply Hall. lia.
Qed.

Lemma count_bounds : forall i input substring, 0 <= i ->
  0 <= count_matches_upto i input substring <= i.
Proof.
  intros i input substring Hi. unfold count_matches_upto.
  remember (Z.to_nat i) as fuel eqn:Hf.
  assert (Hi2 : Z.of_nat fuel = i) by (rewrite Hf; rewrite Z2Nat.id by lia; reflexivity).
  clear Hf Hi. revert i Hi2.
  induction fuel as [|fuel' IH]; intros i Hi2.
  - simpl. rewrite <- Hi2. simpl. lia.
  - cbn [count_matches_upto_nat].
    assert (Hfuel' : 0 <= count_matches_upto_nat fuel' input substring <= Z.of_nat fuel').
    { apply (IH (Z.of_nat fuel')). reflexivity. }
    destruct (match_at_zb (Z.of_nat fuel') input substring); rewrite <- Hi2; rewrite Nat2Z.inj_succ; lia.
Qed.

(* ======================================================================= *)
(* Verification-condition proofs.                                          *)
(* ======================================================================= *)

Lemma proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  assert (Hb : 0 <= count_matches_upto i_2 l sub <= i_2) by (apply count_bounds; lia).
  entailer!.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  match goal with H : retval_2 = m |- _ => rewrite H end.
  match goal with H : retval = n |- _ => rewrite H end.
  entailer!.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 : p018_how_many_times_entail_wit_2.
Proof.
  pre_process. entailer!.
  unfold match_progress, match_prefix. split.
  - intros _ k Hk. lia.
  - intros H'. exfalso. lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process. entailer!.
  assert (HL : Zlength l = n) by lia.
  assert (HS : Zlength sub = m) by lia.
  match goal with Hne : Znth _ _ _ <> Znth _ _ _ |- _ =>
    rewrite (app_Znth1 0 l (cons 0 nil) (i_2 + j_2)) in Hne by lia;
    rewrite (app_Znth1 0 sub (cons 0 nil) j_2) in Hne by lia;
    unfold match_progress; split;
    [ intros Hbad; exfalso; lia
    | intros _; unfold mismatch_prefix; exists j_2; split; [lia | exact Hne] ]
  end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process. entailer!.
  assert (HL : Zlength l = n) by lia.
  assert (HS : Zlength sub = m) by lia.
  match goal with Heq : Znth _ _ _ = Znth _ _ _ |- _ =>
    rewrite (app_Znth1 0 l (cons 0 nil) (i_2 + j_2)) in Heq by lia;
    rewrite (app_Znth1 0 sub (cons 0 nil) j_2) in Heq by lia;
    match goal with Hmp : match_progress _ _ _ _ _ |- _ => destruct Hmp as [Hm1 Hm0] end;
    unfold match_progress; split;
    [ intros Hok; specialize (Hm1 Hok); unfold match_prefix in *; intros k Hk;
      destruct (Z.eq_dec k j_2) as [Hkj | Hkj];
      [ subst k; exact Heq | apply Hm1; lia ]
    | intros Hok; specialize (Hm0 Hok); unfold mismatch_prefix in *;
      destruct Hm0 as [k [Hk Hne]]; exists k; split; [lia | exact Hne] ]
  end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process. entailer!.
  assert (HS : Zlength sub = m) by lia.
  assert (HL : Zlength l = n) by lia.
  match goal with Hmp : match_progress _ _ _ _ _ |- _ => destruct Hmp as [Hm1 Hm0] end.
  assert (Hmp : match_prefix i m l sub) by (replace m with j by lia; apply Hm1; lia).
  assert (Hmatch : match_at_zb i l sub = true).
  { apply match_at_zb_true; try lia.
    intros k Hk. unfold match_prefix in Hmp. apply Hmp. lia. }
  rewrite count_step by lia.
  assert (Hif : (if match_at_zb i l sub then 1 else 0) = 1) by (rewrite Hmatch; reflexivity).
  rewrite Hif. lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process. entailer!.
  assert (HS : Zlength sub = m) by lia.
  assert (HL : Zlength l = n) by lia.
  match goal with Hmp : match_progress _ _ _ _ _ |- _ => destruct Hmp as [Hm1 Hm0] end.
  assert (Hmis : mismatch_prefix i m l sub) by (replace m with j by lia; apply Hm0; lia).
  assert (Hmatch : match_at_zb i l sub = false).
  { apply match_at_zb_false_mismatch; try lia.
    unfold mismatch_prefix in Hmis. destruct Hmis as [k [Hk Hne]].
    exists k. split; [lia | exact Hne]. }
  rewrite count_step by lia.
  assert (Hif : (if match_at_zb i l sub then 1 else 0) = 0) by (rewrite Hmatch; reflexivity).
  rewrite Hif. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process. entailer!.
  assert (HS : Zlength sub = m) by lia.
  assert (HL : Zlength l = n) by lia.
  unfold problem_18_spec. rewrite HL.
  match goal with H : out = count_matches_upto i l sub |- _ => rewrite H end.
  symmetry. apply count_upto_stable.
  - lia.
  - intros k Hk. apply match_at_zb_no_fit. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process. entailer!.
  unfold problem_18_spec. symmetry. apply count_upto_no_fit. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process. entailer!.
  unfold problem_18_spec. symmetry. apply count_upto_empty. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process. entailer!.
  unfold problem_18_spec. symmetry.
  assert (HL0 : Zlength l = 0) by lia.
  rewrite HL0. apply count0.
Qed.
