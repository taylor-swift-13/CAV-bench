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
From SimpleC.EE.CAV.verify_20260702_23431012081_p018_how_many_times Require Import p018_how_many_times_goal.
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
  subst retval retval_2.
  Left.
  entailer!.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_1 : p018_how_many_times_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix.
  split.
  - intros Hok k Hk. lia.
  - intros Hok. discriminate Hok.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_2 : p018_how_many_times_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix.
  split.
  - intros Hok k Hk. lia.
  - intros Hok. discriminate Hok.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen : Zlength (l ++ 0 :: nil) = n + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzl : Zlength l = n) by lia
  end.
  match goal with
  | Hlen : Zlength (sub ++ 0 :: nil) = m + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzs : Zlength sub = m) by lia
  end.
  Right.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix in *.
  assert (Hplain : Znth (i + j) l 0 <> Znth j sub 0).
  { intro Heq.
    apply H.
    rewrite app_Znth1 by (rewrite Hzl; lia).
    rewrite app_Znth1 by (rewrite Hzs; lia).
    exact Heq. }
  split.
  - intros Hbad. discriminate Hbad.
  - intros _. exists j. split; [lia | exact Hplain].
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen : Zlength (l ++ 0 :: nil) = n + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzl : Zlength l = n) by lia
  end.
  match goal with
  | Hlen : Zlength (sub ++ 0 :: nil) = m + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzs : Zlength sub = m) by lia
  end.
  Right.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix in *.
  assert (Hplain : Znth (i + j) l 0 <> Znth j sub 0).
  { intro Heq.
    apply H.
    rewrite app_Znth1 by (rewrite Hzl; lia).
    rewrite app_Znth1 by (rewrite Hzs; lia).
    exact Heq. }
  split.
  - intros Hbad. discriminate Hbad.
  - intros _. exists j. split; [lia | exact Hplain].
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  Right.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix in *.
  split.
  - intros Hbad.
    match goal with
    | Hok : ok = 0 |- _ => rewrite Hok in Hbad; discriminate Hbad
    end.
  - intros _.
    match goal with
    | Hok : ?okv = 0,
      Hmp : (?okv = 1 -> _) /\ (?okv = 0 -> _) |- _ =>
        destruct Hmp as [_ Hm];
        pose proof (Hm Hok) as Hmis;
        destruct Hmis as [k [Hk Hneq]];
        exists k;
        split; [lia | exact Hneq]
    end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength; Intros.
  match goal with
  | Hlen : Zlength (l ++ 0 :: nil) = n + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzl : Zlength l = n) by lia
  end.
  match goal with
  | Hlen : Zlength (sub ++ 0 :: nil) = m + 1 |- _ =>
      rewrite Zlength_app_cons in Hlen;
      assert (Hzs : Zlength sub = m) by lia
  end.
  Left.
  entailer!.
  unfold match_progress, match_prefix, mismatch_prefix in *.
  assert (Heq_plain : Znth (i + j) l 0 = Znth j sub 0).
  { rewrite app_Znth1 in H by (rewrite Hzl; lia).
    rewrite app_Znth1 in H by (rewrite Hzs; lia).
    exact H. }
  split.
  - intros _ k Hk.
    match goal with
    | Hok : ?okv = 1,
      Hmp : (?okv = 1 -> _) /\ (?okv = 0 -> _) |- _ =>
        destruct Hmp as [Hp _];
        pose proof (Hp Hok) as Hpref
    end.
    destruct (Z_lt_ge_dec k j) as [Hlt | Hge].
    + apply Hpref. lia.
    + assert (k = j) by lia. subst k. exact Heq_plain.
  - intros Hbad.
    match goal with
    | Hok : ok = 1 |- _ => rewrite Hok in Hbad; discriminate Hbad
    end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  Right.
  entailer!.
  assert (Hj : j = m) by lia.
  subst j.
  assert (Hpref : match_prefix i m l sub).
  { destruct H15 as [Hp _]. apply Hp. exact H13. }
  assert (Hmatch : match_at_zb i l sub = true).
  {
    unfold match_at_zb.
    apply andb_true_iff. split.
    - apply andb_true_iff. split.
      + apply Z.ltb_lt. rewrite H2. lia.
      + apply Z.leb_le. rewrite H1, H2. lia.
    - assert (Hi_hi : 0 <= i /\ i + m <= Zlength l).
      { rewrite H1. lia. }
      assert (Hsublist : sublist i (i + m) l = sub).
      {
        apply (proj2 (list_eq_ext (sublist i (i + m) l) sub 0)).
        split.
        - rewrite Zlength_sublist.
          + rewrite H2. lia.
          + destruct Hi_hi as [Hi0 Hhi]. split; lia.
        - intros k Hk.
          assert (Hk' : 0 <= k < m).
          {
            rewrite Zlength_sublist in Hk.
            - lia.
            - destruct Hi_hi as [Hi0 Hhi]. split; lia.
          }
          rewrite Znth_sublist by (destruct Hi_hi as [Hi0 _]; lia).
          replace (k + i) with (i + k) by lia.
          apply Hpref. exact Hk'.
      }
      rewrite H2.
      rewrite Hsublist.
      clear Hsublist.
      assert (Hlist_refl : forall xs : list Z, list_eq_zb xs xs = true).
      {
        intro xs.
        induction xs as [| a xs IH]; simpl.
        - reflexivity.
        - rewrite Z.eqb_refl, IH. reflexivity.
      }
      apply Hlist_refl.
  }
  unfold count_matches_upto in H14 |- *.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  rewrite H14, Hmatch.
  lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  Left.
  entailer!.
  assert (Hj : j = m) by lia.
  subst j.
  destruct H15 as [_ Hmis].
  pose proof (Hmis H13) as Hmismatch.
  destruct Hmismatch as [k [Hk Hneq]].
  unfold count_matches_upto in H14 |- *.
  replace (i + 1) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  rewrite H14.
  destruct (match_at_zb i l sub) eqn:Hmatch; [| lia].
  exfalso.
  assert (Hlist_eq_true : forall xs ys : list Z, list_eq_zb xs ys = true -> xs = ys).
  {
    induction xs as [| a xs IH]; destruct ys as [| b ys]; simpl; intros Heq;
      try discriminate; auto.
    apply andb_true_iff in Heq as [Hab Hrest].
    apply Z.eqb_eq in Hab. subst b.
    f_equal. apply IH. exact Hrest.
  }
  unfold match_at_zb in Hmatch.
  apply andb_true_iff in Hmatch as [Hbounds Hlist].
  apply andb_true_iff in Hbounds as [_ Hle].
  apply Z.leb_le in Hle.
  rewrite H2 in Hle.
  apply Hlist_eq_true in Hlist.
  rewrite <- Hlist in Hneq.
  rewrite Znth_sublist in Hneq by lia.
  apply Hneq.
  replace (i + k) with (k + i) by lia.
  reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      assert (Hi : i = n - m + 1) by lia.
      subst i.
      unfold problem_18_spec.
      rewrite H13, H0.
      assert (Hstep :
        forall k : Z,
          n - m + 1 <= k < n ->
          count_matches_upto (k + 1) l sub = count_matches_upto k l sub).
      {
        intros k Hk.
        unfold count_matches_upto.
        replace (k + 1) with (Z.succ k) by lia.
        rewrite Z2Nat.inj_succ by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat k)) with k by lia.
        assert (Hfalse : match_at_zb k l sub = false).
        {
          unfold match_at_zb.
          rewrite H1, H0.
          assert (Hpos : (0 <? m)%Z = true) by (apply Z.ltb_lt; lia).
          assert (Hfar : (k + m <=? n)%Z = false) by (apply Z.leb_gt; lia).
          rewrite Hpos, Hfar.
          reflexivity.
        }
        rewrite Hfalse. lia.
      }
      assert (Htail :
        forall d : nat,
          (d <= Z.to_nat (m - 1))%nat ->
          count_matches_upto (n - m + 1 + Z.of_nat d) l sub =
          count_matches_upto (n - m + 1) l sub).
      {
        intros d Hd.
        induction d as [| d IH].
        - simpl. rewrite Z.add_0_r. reflexivity.
        - assert (Hd' : (d <= Z.to_nat (m - 1))%nat) by lia.
          specialize (IH Hd').
          rewrite <- IH.
          replace (n - m + 1 + Z.of_nat (S d))
            with ((n - m + 1 + Z.of_nat d) + 1) by lia.
          apply Hstep.
          split.
          + lia.
          + assert (Hd_nat : Z.of_nat (S d) <= Z.of_nat (Z.to_nat (m - 1))) by lia.
            rewrite Z2Nat.id in Hd_nat by lia.
            lia.
      }
      assert (Htop : (Z.to_nat (m - 1) <= Z.to_nat (m - 1))%nat) by lia.
      pose proof (Htail (Z.to_nat (m - 1)) Htop) as Hconst.
      replace (count_matches_upto n l sub) with
        (count_matches_upto (n - m + 1 + Z.of_nat (Z.to_nat (m - 1))) l sub) by
        (f_equal; rewrite Z2Nat.id by lia; lia).
      exact (eq_sym Hconst).
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      assert (Hi : i = n - m + 1) by lia.
      subst i.
      unfold problem_18_spec.
      rewrite H13, H0.
      assert (Hstep :
        forall k : Z,
          n - m + 1 <= k < n ->
          count_matches_upto (k + 1) l sub = count_matches_upto k l sub).
      {
        intros k Hk.
        unfold count_matches_upto.
        replace (k + 1) with (Z.succ k) by lia.
        rewrite Z2Nat.inj_succ by lia.
        simpl.
        replace (Z.of_nat (Z.to_nat k)) with k by lia.
        assert (Hfalse : match_at_zb k l sub = false).
        {
          unfold match_at_zb.
          rewrite H1, H0.
          assert (Hpos : (0 <? m)%Z = true) by (apply Z.ltb_lt; lia).
          assert (Hfar : (k + m <=? n)%Z = false) by (apply Z.leb_gt; lia).
          rewrite Hpos, Hfar.
          reflexivity.
        }
        rewrite Hfalse. lia.
      }
      assert (Htail :
        forall d : nat,
          (d <= Z.to_nat (m - 1))%nat ->
          count_matches_upto (n - m + 1 + Z.of_nat d) l sub =
          count_matches_upto (n - m + 1) l sub).
      {
        intros d Hd.
        induction d as [| d IH].
        - simpl. rewrite Z.add_0_r. reflexivity.
        - assert (Hd' : (d <= Z.to_nat (m - 1))%nat) by lia.
          specialize (IH Hd').
          rewrite <- IH.
          replace (n - m + 1 + Z.of_nat (S d))
            with ((n - m + 1 + Z.of_nat d) + 1) by lia.
          apply Hstep.
          split.
          + lia.
          + assert (Hd_nat : Z.of_nat (S d) <= Z.of_nat (Z.to_nat (m - 1))) by lia.
            rewrite Z2Nat.id in Hd_nat by lia.
            lia.
      }
      assert (Htop : (Z.to_nat (m - 1) <= Z.to_nat (m - 1))%nat) by lia.
      pose proof (Htail (Z.to_nat (m - 1)) Htop) as Hconst.
      replace (count_matches_upto n l sub) with
        (count_matches_upto (n - m + 1 + Z.of_nat (Z.to_nat (m - 1))) l sub) by
        (f_equal; rewrite Z2Nat.id by lia; lia).
      exact (eq_sym Hconst).
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial. exact H18.
    + dump_pre_spatial.
      assert (Hm_gt_n : m > n) by lia.
      assert (Hm_pos : 0 < m) by lia.
      assert (Hfalse :
        forall k : Z, 0 <= k < n -> match_at_zb k l sub = false).
      {
        intros k Hk.
        unfold match_at_zb.
        rewrite H13, H12.
        assert (Hpos : (0 <? m)%Z = true) by (apply Z.ltb_lt; lia).
        assert (Hfar : (k + m <=? n)%Z = false) by (apply Z.leb_gt; lia).
        rewrite Hpos, Hfar.
        reflexivity.
      }
      assert (Hzero :
        forall fuel : nat,
          (fuel <= Z.to_nat n)%nat ->
          count_matches_upto_nat fuel l sub = 0).
      {
        intros fuel Hfuel.
        induction fuel as [| fuel IH].
        - reflexivity.
        - simpl.
          rewrite IH by lia.
          assert (Hfuel_nat : Z.of_nat (S fuel) <= Z.of_nat (Z.to_nat n)) by lia.
          rewrite Z2Nat.id in Hfuel_nat by lia.
          assert (Hk : 0 <= Z.of_nat fuel < n) by lia.
          rewrite Hfalse by exact Hk.
          lia.
      }
      unfold problem_18_spec, count_matches_upto.
      rewrite H12.
      pose proof (Hzero (Z.to_nat n) (le_n _)) as Hz.
      rewrite Hz.
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial.
      assert (Hm0 : m = 0) by lia.
      assert (Hfalse :
        forall k : Z, 0 <= k < n -> match_at_zb k l sub = false).
      {
        intros k Hk.
        unfold match_at_zb.
        rewrite H12, H11, Hm0.
        assert (Hempty : (0 <? 0)%Z = false) by reflexivity.
        rewrite Hempty.
        reflexivity.
      }
      assert (Hzero :
        forall fuel : nat,
          (fuel <= Z.to_nat n)%nat ->
          count_matches_upto_nat fuel l sub = 0).
      {
        intros fuel Hfuel.
        induction fuel as [| fuel IH].
        - reflexivity.
        - simpl.
          rewrite IH by lia.
          assert (Hfuel_nat : Z.of_nat (S fuel) <= Z.of_nat (Z.to_nat n)) by lia.
          rewrite Z2Nat.id in Hfuel_nat by lia.
          assert (Hk : 0 <= Z.of_nat fuel < n) by lia.
          rewrite Hfalse by exact Hk.
          lia.
      }
      unfold problem_18_spec, count_matches_upto.
      rewrite H11.
      pose proof (Hzero (Z.to_nat n) (le_n _)) as Hz.
      rewrite Hz.
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_5 : p018_how_many_times_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial.
      assert (Hzl0 : Zlength l = 0) by lia.
      unfold problem_18_spec, count_matches_upto.
      rewrite Hzl0.
      simpl.
      reflexivity.
Qed.
