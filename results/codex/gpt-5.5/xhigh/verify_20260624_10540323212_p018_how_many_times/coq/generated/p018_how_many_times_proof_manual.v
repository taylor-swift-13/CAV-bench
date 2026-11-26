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
From SimpleC.EE.CAV.verify_20260624_10540323212_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - rewrite H2, H5.
    cancel ((( &( "n0" ) )) # Int  |-> n).
    cancel ((( &( "m0" ) )) # Int  |-> m).
    cancel (CharArray.full str_pre (n + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub ++ 0 :: nil)).
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      try (unfold count_matches_upto; simpl; reflexivity).
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_1 : p018_how_many_times_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hbad.
    + intros k Hk. lia.
    + discriminate.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_2 : p018_how_many_times_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hbad.
    + intros k Hk. lia.
    + discriminate.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hok.
    + discriminate.
    + exists j; split; [lia |].
      rewrite (app_Znth1 0 l (0 :: nil) (i + j)) in H by lia.
      rewrite (app_Znth1 0 sub (0 :: nil) j) in H by lia.
      exact H.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hok.
    + discriminate.
    + exists j; split; [lia |].
      rewrite (app_Znth1 0 l (0 :: nil) (i + j)) in H by lia.
      rewrite (app_Znth1 0 sub (0 :: nil) j) in H by lia.
      exact H.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  Right.
  match goal with H : ok = 0 |- _ => subst ok end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hmp : match_progress i j 0 l sub |- _ =>
        unfold match_progress, match_prefix, mismatch_prefix in Hmp;
        destruct Hmp as [_ Hmis]
    end.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hok.
    + discriminate.
    + specialize (Hmis eq_refl) as [k [Hrange Hneq]].
      exists k; split; [lia | exact Hneq].
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  match goal with H : ok = 1 |- _ => subst ok end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hmp : match_progress i j 1 l sub |- _ =>
        unfold match_progress, match_prefix, mismatch_prefix in Hmp;
        destruct Hmp as [Hpref _]
    end.
    unfold match_progress, match_prefix, mismatch_prefix.
    split; intros Hok.
    + intros k Hk.
      assert (Hcase : k < j \/ k = j) by lia.
      destruct Hcase as [Hlt | Heqk].
      * apply Hpref; [reflexivity | lia].
      * subst k.
        rewrite (app_Znth1 0 l (0 :: nil) (i + j)) in H by lia.
        rewrite (app_Znth1 0 sub (0 :: nil) j) in H by lia.
        exact H.
    + discriminate.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  Right.
  match goal with H : ok = 1 |- _ => subst ok end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hmp : match_progress i j 1 l sub |- _ =>
        unfold match_progress, match_prefix, mismatch_prefix in Hmp;
        destruct Hmp as [Hpref _]
    end.
    assert (Hjm : j = m) by lia.
    subst j.
    assert (Hlist_eq_zb_refl : forall xs, list_eq_zb xs xs = true).
    {
      induction xs; simpl; [reflexivity |].
      rewrite Z.eqb_refl, IHxs. reflexivity.
    }
    assert (Hsubeq : sublist i (i + Zlength sub) l = sub).
    {
      apply (proj2 (list_eq_ext (sublist i (i + Zlength sub) l) sub 0)).
      split.
      - rewrite Zlength_sublist by lia. lia.
      - intros k Hk.
        assert (Hk_sub : 0 <= k < Zlength sub).
        {
          assert (Hsub_len : Zlength (sublist i (i + Zlength sub) l) = Zlength sub).
          { rewrite Zlength_sublist by lia. lia. }
          lia.
        }
        rewrite Znth_sublist by lia.
        replace (k + i) with (i + k) by lia.
        apply Hpref; [reflexivity | lia].
    }
    assert (Hmatch : match_at_zb i l sub = true).
    {
      unfold match_at_zb.
      apply andb_true_intro; split.
      - apply andb_true_intro; split.
        + apply Z.ltb_lt. lia.
        + apply Z.leb_le. lia.
      - rewrite Hsubeq. apply Hlist_eq_zb_refl.
    }
    assert (Hstep :
      count_matches_upto (i + 1) l sub =
      count_matches_upto i l sub + if match_at_zb i l sub then 1 else 0).
    {
      unfold count_matches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    rewrite Hstep, Hmatch. lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  Left.
  match goal with H : ok = 0 |- _ => subst ok end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    match goal with
    | Hmp : match_progress i j 0 l sub |- _ =>
        unfold match_progress, match_prefix, mismatch_prefix in Hmp;
        destruct Hmp as [_ Hmis]
    end.
    assert (Hjm : j = m) by lia.
    subst j.
    specialize (Hmis eq_refl) as [k [Hkr Hneq]].
    assert (Hlist_eq_zb_eq : forall xs ys,
      list_eq_zb xs ys = true -> xs = ys).
    {
      induction xs; destruct ys; simpl; intros Hleq; try discriminate.
      - reflexivity.
      - apply andb_true_iff in Hleq as [Ha Htail].
        apply Z.eqb_eq in Ha.
        subst z.
        f_equal.
        apply IHxs. exact Htail.
    }
    assert (Hmatch_false : match_at_zb i l sub = false).
    {
      destruct (match_at_zb i l sub) eqn:Hmatch; [exfalso | reflexivity].
      unfold match_at_zb in Hmatch.
      apply andb_true_iff in Hmatch as [_ Hleq].
      apply Hlist_eq_zb_eq in Hleq.
      assert (Hpoint : Znth (i + k) l 0 = Znth k sub 0).
      {
        rewrite <- Hleq.
        rewrite Znth_sublist by lia.
        replace (k + i) with (i + k) by lia.
        reflexivity.
      }
      contradiction.
    }
    assert (Hstep :
      count_matches_upto (i + 1) l sub =
      count_matches_upto i l sub + if match_at_zb i l sub then 1 else 0).
    {
      unfold count_matches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      reflexivity.
    }
    rewrite Hstep, Hmatch_false. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hi_eq : i = n - m + 1) by lia.
    assert (Hno_match_ge_i : forall q,
      i <= q -> match_at_zb q l sub = false).
    {
      intros q Hq.
      unfold match_at_zb.
      destruct (andb (0 <? Zlength sub)%Z (q + Zlength sub <=? Zlength l)%Z) eqn:Hbounds; simpl.
      - apply andb_true_iff in Hbounds as [_ Hle].
        apply Z.leb_le in Hle.
        lia.
      - reflexivity.
    }
    assert (Htail : forall t,
      count_matches_upto_nat (Z.to_nat i + t)%nat l sub =
      count_matches_upto_nat (Z.to_nat i) l sub).
    {
      induction t.
      - rewrite Nat.add_0_r. reflexivity.
      - replace (Z.to_nat i + S t)%nat with (S (Z.to_nat i + t)) by lia.
        simpl.
        rewrite IHt.
        assert (Hq_ge : i <= Z.of_nat (Z.to_nat i + t)).
        {
          rewrite Nat2Z.inj_add.
          rewrite Z2Nat.id by lia.
          lia.
        }
        rewrite Hno_match_ge_i by exact Hq_ge.
        lia.
    }
    unfold problem_18_spec.
    rewrite H7, H21.
    unfold count_matches_upto.
    replace (Z.to_nat n) with (Z.to_nat i + (Z.to_nat n - Z.to_nat i))%nat by lia.
    rewrite Htail.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hi_eq : i = n - m + 1) by lia.
    assert (Hno_match_ge_i : forall q,
      i <= q -> match_at_zb q l sub = false).
    {
      intros q Hq.
      unfold match_at_zb.
      destruct (andb (0 <? Zlength sub)%Z (q + Zlength sub <=? Zlength l)%Z) eqn:Hbounds; simpl.
      - apply andb_true_iff in Hbounds as [_ Hle].
        apply Z.leb_le in Hle.
        lia.
      - reflexivity.
    }
    assert (Htail : forall t,
      count_matches_upto_nat (Z.to_nat i + t)%nat l sub =
      count_matches_upto_nat (Z.to_nat i) l sub).
    {
      induction t.
      - rewrite Nat.add_0_r. reflexivity.
      - replace (Z.to_nat i + S t)%nat with (S (Z.to_nat i + t)) by lia.
        simpl.
        rewrite IHt.
        assert (Hq_ge : i <= Z.of_nat (Z.to_nat i + t)).
        {
          rewrite Nat2Z.inj_add.
          rewrite Z2Nat.id by lia.
          lia.
        }
        rewrite Hno_match_ge_i by exact Hq_ge.
        lia.
    }
    unfold problem_18_spec.
    rewrite H7, H21.
    unfold count_matches_upto.
    replace (Z.to_nat n) with (Z.to_nat i + (Z.to_nat n - Z.to_nat i))%nat by lia.
    rewrite Htail.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hcount_zero : forall fuel,
      (forall q, 0 <= q < Z.of_nat fuel -> match_at_zb q l sub = false) ->
      count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel; intros Hall; simpl.
      - reflexivity.
      - rewrite IHfuel.
        + assert (Hfalse : match_at_zb (Z.of_nat fuel) l sub = false).
          { apply Hall. lia. }
          rewrite Hfalse. lia.
        + intros q Hq. apply Hall. lia.
    }
    assert (Hno_match : forall q,
      0 <= q -> match_at_zb q l sub = false).
    {
      intros q Hq.
      unfold match_at_zb.
      destruct (andb (0 <? Zlength sub)%Z (q + Zlength sub <=? Zlength l)%Z) eqn:Hbounds; simpl.
      - apply andb_true_iff in Hbounds as [_ Hle].
        apply Z.leb_le in Hle.
        lia.
      - reflexivity.
    }
    unfold problem_18_spec, count_matches_upto.
    rewrite H12.
    symmetry.
    apply Hcount_zero.
    intros q Hq. apply Hno_match. lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hcount_zero : forall fuel,
      (forall q, 0 <= q < Z.of_nat fuel -> match_at_zb q l sub = false) ->
      count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel; intros Hall; simpl.
      - reflexivity.
      - rewrite IHfuel.
        + assert (Hfalse : match_at_zb (Z.of_nat fuel) l sub = false).
          { apply Hall. lia. }
          rewrite Hfalse. lia.
        + intros q Hq. apply Hall. lia.
    }
    assert (Hno_match : forall q,
      match_at_zb q l sub = false).
    {
      intros q.
      unfold match_at_zb.
      destruct (0 <? Zlength sub)%Z eqn:Hlt; simpl.
      - apply Z.ltb_lt in Hlt. lia.
      - destruct (q + Zlength sub <=? Zlength l)%Z; reflexivity.
    }
    unfold problem_18_spec, count_matches_upto.
    rewrite H11.
    symmetry.
    apply Hcount_zero.
    intros q Hq. apply Hno_match.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_5 : p018_how_many_times_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    unfold problem_18_spec, count_matches_upto.
    match goal with Hlen : Zlength l = n |- _ => rewrite Hlen end.
    assert (Hn0 : n = 0) by lia.
    rewrite Hn0.
    simpl.
    reflexivity.
Qed.
