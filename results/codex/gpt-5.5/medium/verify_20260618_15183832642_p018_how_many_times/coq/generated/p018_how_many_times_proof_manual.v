Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Sorting.Permutation.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_15183832642_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_19 :
  p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_bound:
    forall fuel input substring,
      0 <= count_matches_upto_nat fuel input substring <= Z.of_nat fuel).
  {
    induction fuel as [| fuel IH]; intros input substring; simpl.
    - lia.
    - pose proof (IH input substring).
      destruct (match_at_zb (Z.of_nat fuel) input substring); lia.
  }
  assert (Hout_bounds : 0 <= out <= i).
  {
    match goal with
    | Hout : out = count_matches_upto i l sub |- _ => rewrite Hout
    end.
    unfold count_matches_upto.
    specialize (Hcount_bound (Z.to_nat i) l sub).
    rewrite Z2Nat.id in Hcount_bound by lia.
    lia.
  }
  assert (Hi_next : i + 1 <= n) by lia.
  pre_process; change INT_MAX with 2147483647 in *;
    change INT_MIN with (-2147483648) in *; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 :
  p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  unfold count_matches_upto.
  simpl.
  subst retval retval_2.
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 :
  p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
  assert (Hmp : match_progress i 0 1 l sub).
  {
    unfold match_progress, match_prefix, mismatch_prefix.
    split.
    - intros _. intros k Hk. lia.
    - intros Hbad. discriminate.
  }
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 :
  p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hneq_list : Znth (i + j) l 0 <> Znth j sub 0).
  {
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    exact H.
  }
  assert (Hmp : match_progress i (j + 1) 0 l sub).
  {
    unfold match_progress, match_prefix, mismatch_prefix.
    split.
    - intros Hbad. discriminate.
    - intros _. exists j. split; [lia | exact Hneq_list].
  }
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 :
  p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  assert (Heq_list : Znth (i + j) l 0 = Znth j sub 0).
  {
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    exact H.
  }
  assert (Hmp : match_progress i (j + 1) ok l sub).
  {
    match goal with
    | Hprog : match_progress i j ok l sub |- _ =>
        destruct Hprog as [Hmatch Hmismatch]
    end.
    unfold match_progress, match_prefix, mismatch_prefix in *.
    split.
    - intros Hok k Hk.
      destruct (Z_lt_ge_dec k j) as [Hlt | Hge].
      + apply Hmatch; [exact Hok | lia].
      + assert (k = j) by lia. subst. exact Heq_list.
    - intros Hok0.
      destruct (Hmismatch Hok0) as [k [Hrange Hneq]].
      exists k. split; [lia | exact Hneq].
  }
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 :
  p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hj_m : j = m) by lia.
  subst j.
  assert (Hcount_step :
    count_matches_upto (i + 1) l sub =
    count_matches_upto i l sub + if match_at_zb i l sub then 1 else 0).
  {
    unfold count_matches_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hmatch_at : match_at_zb i l sub = true).
  {
    match goal with
    | Hprog : match_progress i m ok l sub |- _ =>
        destruct Hprog as [Hmatch _]
    end.
    pose proof (Hmatch ltac:(lia)) as Hprefix.
    unfold match_prefix in Hprefix.
    assert (Hsublist_eq : sublist i (i + Zlength sub) l = sub).
    {
      apply (proj2 (@list_eq_ext Z (sublist i (i + Zlength sub) l) sub 0)).
      split.
      - rewrite Zlength_sublist by lia. lia.
      - intros k Hk.
        match goal with
        | Hlen_sub : Zlength sub = m |- _ => rewrite Hlen_sub in Hk
        end.
        rewrite Zlength_sublist in Hk by lia.
        rewrite Znth_sublist by lia.
        replace (k + i) with (i + k) by lia.
        apply Hprefix. lia.
    }
    unfold match_at_zb.
    rewrite Hsublist_eq.
    match goal with
    | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
    end.
    match goal with
    | Hlen_sub : Zlength sub = m |- _ => rewrite Hlen_sub
    end.
    replace (Z.ltb 0 m) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (Z.leb (i + m) n) with true by (symmetry; apply Z.leb_le; lia).
    simpl.
    assert (Hlist_eq_zb_refl : forall xs, list_eq_zb xs xs = true).
    {
      induction xs as [| x xs IH]; simpl; auto.
      rewrite Z.eqb_refl, IH. reflexivity.
    }
    apply Hlist_eq_zb_refl.
  }
  rewrite Hcount_step, Hmatch_at.
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 :
  p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hj_m : j = m) by lia.
  assert (Hok0 : ok = 0) by lia.
  subst j.
  assert (Hcount_step :
    count_matches_upto (i + 1) l sub =
    count_matches_upto i l sub + if match_at_zb i l sub then 1 else 0).
  {
    unfold count_matches_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hlist_eq_zb_true :
    forall xs ys, list_eq_zb xs ys = true -> xs = ys).
  {
    induction xs as [| x xs IH]; intros [| y ys] Heq; simpl in Heq;
      try discriminate; auto.
    apply andb_true_iff in Heq as [Hxy Htail].
    apply Z.eqb_eq in Hxy.
    subst y. f_equal. apply IH. exact Htail.
  }
  assert (Hmatch_at : match_at_zb i l sub = false).
  {
    destruct (match_at_zb i l sub) eqn:Hmatch; auto.
    match goal with
    | Hprog : match_progress i m ok l sub |- _ =>
        destruct Hprog as [_ Hmismatch]
    end.
    pose proof (Hmismatch Hok0) as [k [Hkr Hneq]].
    unfold match_at_zb in Hmatch.
    apply andb_true_iff in Hmatch as [Hab Hlist].
    apply andb_true_iff in Hab as [_ _].
    pose proof (Hlist_eq_zb_true _ _ Hlist) as Hsublist_eq.
    assert (Heq_at :
      Znth k (sublist i (i + Zlength sub) l) 0 = Znth k sub 0).
    {
      rewrite Hsublist_eq. reflexivity.
    }
    rewrite Znth_sublist in Heq_at by lia.
    replace (k + i) with (i + k) in Heq_at by lia.
    contradiction.
  }
  rewrite Hcount_step, Hmatch_at.
  pre_process; lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 :
  p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  assert (Hi_exit : i = n - m + 1) by lia.
  subst i.
  assert (Hno_late :
    forall q, n - m + 1 <= q -> q < n -> match_at_zb q l sub = false).
  {
    intros q Hq_low Hq_high.
    unfold match_at_zb.
    match goal with
    | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
    end.
    match goal with
    | Hlen_sub : Zlength sub = m |- _ => rewrite Hlen_sub
    end.
    replace (Z.leb (q + m) n) with false by
      (symmetry; apply Z.leb_gt; lia).
    destruct (Z.ltb 0 m); reflexivity.
  }
  assert (Hstable_nat :
    forall fuel,
      (Z.to_nat (n - m + 1) <= fuel)%nat ->
      Z.of_nat fuel <= n ->
      count_matches_upto_nat fuel l sub =
      count_matches_upto_nat (Z.to_nat (n - m + 1)) l sub).
  {
    induction fuel as [| fuel IH]; intros Hge Hle.
    - assert (Hpos : 0 < n - m + 1) by lia.
      assert (Ht0 : Z.to_nat (n - m + 1) = O) by lia.
      rewrite <- (Z2Nat.id (n - m + 1)) in Hpos by lia.
      replace (Z.of_nat (Z.to_nat (n - m + 1))) with 0 in Hpos by
        (rewrite Ht0; reflexivity).
      lia.
    - destruct (Nat.eq_dec (S fuel) (Z.to_nat (n - m + 1))) as [Heq | Hneq].
      + rewrite Heq. reflexivity.
      + simpl.
        assert (Ht_le_fuel : (Z.to_nat (n - m + 1) <= fuel)%nat) by lia.
        assert (Hfuel_le_n : Z.of_nat fuel <= n) by lia.
        rewrite (IH Ht_le_fuel Hfuel_le_n).
        assert (Hfuel_low : n - m + 1 <= Z.of_nat fuel).
        {
          assert (Hnonneg : 0 <= n - m + 1) by lia.
          pose proof (Z2Nat.id _ Hnonneg) as Hto.
          lia.
        }
        assert (Hfuel_high : Z.of_nat fuel < n) by lia.
        rewrite (Hno_late (Z.of_nat fuel) Hfuel_low Hfuel_high).
        lia.
  }
  assert (Hcount_final :
    count_matches_upto (n - m + 1) l sub = count_matches_upto n l sub).
  {
    unfold count_matches_upto.
    symmetry.
    apply Hstable_nat.
    - assert (0 <= n - m + 1) by lia.
      apply Z2Nat.inj_le; lia.
    - rewrite Z2Nat.id by lia. lia.
  }
  assert (Hspec : problem_18_spec l sub out).
  {
    unfold problem_18_spec.
    match goal with
    | Hout : out = count_matches_upto (n - m + 1) l sub |- _ =>
        rewrite Hout
    end.
    match goal with
    | Hlen_l : Zlength l = n |- _ =>
        rewrite Hlen_l
    end.
    exact Hcount_final.
  }
  pre_process; try lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 :
  p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  assert (Hcount_zero : count_matches_upto n l sub = 0).
  {
    unfold count_matches_upto.
    assert (Hzero_fuel :
      forall fuel,
        Z.of_nat fuel <= n ->
        count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel as [| fuel IH]; intros Hfuel_le.
      - reflexivity.
      - simpl.
        rewrite IH by lia.
        unfold match_at_zb.
        match goal with
        | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
        end.
        match goal with
        | Hlen_sub : Zlength sub = m |- _ => rewrite Hlen_sub
        end.
        replace (Z.leb (Z.of_nat fuel + m) n) with false by
          (symmetry; apply Z.leb_gt; lia).
        destruct (Z.ltb 0 m); reflexivity.
    }
    apply Hzero_fuel.
    rewrite Z2Nat.id by lia.
    lia.
  }
  assert (Hspec : problem_18_spec l sub 0).
  {
    unfold problem_18_spec.
    match goal with
    | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
    end.
    symmetry.
    exact Hcount_zero.
  }
  pre_process; try lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 :
  p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  assert (Hm_zero : m = 0) by lia.
  assert (Hcount_zero : count_matches_upto n l sub = 0).
  {
    unfold count_matches_upto.
    assert (Hzero_fuel :
      forall fuel,
        count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel as [| fuel IH].
      - reflexivity.
      - simpl.
        rewrite IH.
        unfold match_at_zb.
        match goal with
        | Hlen_sub : Zlength sub = m |- _ => rewrite Hlen_sub
        end.
        rewrite Hm_zero.
        reflexivity.
    }
    apply Hzero_fuel.
  }
  assert (Hspec : problem_18_spec l sub 0).
  {
    unfold problem_18_spec.
    match goal with
    | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
    end.
    symmetry.
    exact Hcount_zero.
  }
  pre_process; try lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 :
  p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  assert (Hn_zero : n = 0) by lia.
  assert (Hcount_zero : count_matches_upto n l sub = 0).
  {
    unfold count_matches_upto.
    rewrite Hn_zero.
    reflexivity.
  }
  assert (Hspec : problem_18_spec l sub 0).
  {
    unfold problem_18_spec.
    match goal with
    | Hlen_l : Zlength l = n |- _ => rewrite Hlen_l
    end.
    symmetry.
    exact Hcount_zero.
  }
  pre_process; try lia.
Qed.
