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
From SimpleC.EE.CAV.verify_20260611_111242v_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p018_how_many_times.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
    cancel (&("n0") # Int |-> n).
    cancel (&("m0") # Int |-> m).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite sublist_self by lia.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  Exists j.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    rewrite app_Znth1 in H by lia.
    rewrite app_Znth1 in H by lia.
    exact H.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    intros k Hk.
    destruct Hk as [Hk0 Hk1].
    destruct (Z.eq_dec k j) as [-> | Hneq].
    + rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      exact H.
    + match goal with
        | Hforall : forall k : Z, 0 <= k < j -> Znth (i + k) str0 0 = Znth k sub0 0 |- _ =>
            apply Hforall; lia
      end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    intros k Hk.
    match goal with
      | Hforall : forall k : Z, 0 <= k < j -> Znth (i + k) str0 0 = Znth k sub0 0 |- _ =>
          apply Hforall; lia
    end.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  Right.
  Exists k_3.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - dump_pre_spatial.
    assert (sub0 = nil).
    { apply Zlength_nil_inv. lia. }
    subst sub0.
    unfold problem_18_spec, overlapping_occurrence_count.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - dump_pre_spatial.
    assert (str0 = nil).
    { apply Zlength_nil_inv. lia. }
    subst str0.
    unfold problem_18_spec, overlapping_occurrence_count.
    destruct sub0; reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_5_1 : p018_how_many_times_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hprefix_true : forall l r : list Z, starts_with (l ++ r) l = true).
    {
      induction l as [|a l IH]; intros r; simpl.
      - destruct r; reflexivity.
      - rewrite Z.eqb_refl. simpl. exact (IH r).
    }
    assert (Hsub_eq : sublist i (i + m) str0 = sub0).
    {
      apply (proj2 (list_eq_ext _ _ 0)).
      split.
      - rewrite Zlength_sublist; lia.
      - intros k Hk.
        assert (Hkm : 0 <= k < m).
        { rewrite Zlength_sublist in Hk; lia. }
        rewrite Znth_sublist with (lo := i) (i := k) (hi := i + m) (l := str0); [| lia | lia].
        replace (k + i) with (i + k) by lia.
        apply H12. lia.
    }
    rewrite <- H13.
    destruct sub0 as [|a ps].
    { change (Zlength (@nil Z)) with 0 in H1. lia. }
    assert (Htail_eq : sublist (i + 1) (i + m) str0 = ps).
    {
      assert (Hsplit_mid :
        sublist i (i + m) str0 =
        sublist i (i + 1) str0 ++ sublist (i + 1) (i + m) str0).
      { rewrite (sublist_split i (i + m) (i + 1) str0) by lia. reflexivity. }
      rewrite (@sublist_single Z 0 i str0) in Hsplit_mid by lia.
      rewrite Hsub_eq in Hsplit_mid.
      simpl in Hsplit_mid.
      inversion Hsplit_mid.
      reflexivity.
    }
    assert (Htail_split : sublist (i + 1) n str0 = ps ++ sublist (i + m) n str0).
    {
      rewrite (sublist_split (i + 1) n (i + m) str0) by lia.
      rewrite Htail_eq.
      reflexivity.
    }
    rewrite Htail_split.
    rewrite (sublist_split i n (i + m) str0) by lia.
    rewrite Hsub_eq.
    simpl.
    rewrite Hprefix_true.
    rewrite Z.eqb_refl.
    simpl.
    remember (count_matches_on_suffixes (ps ++ sublist (i + m) n str0) (a :: ps)) as c.
    rewrite Z.add_assoc.
    rewrite Z.add_1_r.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_5_2 : p018_how_many_times_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - repeat split_pures.
    all: try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hstarts_with_true_Znth :
      forall text pattern k,
        0 <= k < Zlength pattern ->
        starts_with text pattern = true ->
        Znth k text 0 = Znth k pattern 0).
    {
      induction text as [|x xs IH]; intros pattern k Hrange Hsw.
      - destruct pattern as [|p ps].
        + simpl in Hrange. lia.
        + discriminate.
      - destruct pattern as [|p ps].
        + simpl in Hrange. lia.
        + simpl in Hsw.
          apply andb_true_iff in Hsw as [Heq Hsw].
          simpl in Hrange.
          destruct (Z.eq_dec k 0) as [-> | Hk].
          * simpl. apply Z.eqb_eq in Heq. exact Heq.
          * rewrite !Znth_cons by lia.
            apply IH; lia.
    }
    assert (Hstarts_false : starts_with (sublist i n str0) sub0 = false).
    {
      destruct (starts_with (sublist i n str0) sub0) eqn:Hsw; [| reflexivity].
      exfalso.
      pose proof (Hstarts_with_true_Znth (sublist i n str0) sub0 k) as Heq.
      specialize (Heq ltac:(rewrite H1; lia) Hsw).
      rewrite Znth_sublist in Heq by lia.
      contradiction.
    }
    rewrite H15.
    rewrite (sublist_split i n (i + 1) str0) by lia.
    rewrite sublist_single by lia.
    simpl.
    rewrite Hstarts_false.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - dump_pre_spatial.
    assert (Hcount_zero_short :
      forall text pattern,
        0 < Zlength pattern ->
        Zlength text < Zlength pattern ->
        count_matches_on_suffixes text pattern = 0).
    {
      assert (Hstarts_with_len :
        forall text pattern,
          starts_with text pattern = true ->
          Zlength pattern <= Zlength text).
      {
        induction pattern as [|p ps IH]; intros text Hsw.
        - simpl. lia.
        - destruct text as [|x xs].
          + discriminate.
          + simpl in Hsw.
            apply andb_true_iff in Hsw as [_ Hsw].
            simpl.
            specialize (IH xs Hsw).
            lia.
      }
      induction text as [|x xs IH]; intros pattern Hpat Hlt.
      - reflexivity.
      - destruct pattern as [|p ps].
        + simpl in Hpat. lia.
        + simpl.
          assert (starts_with (x :: xs) (p :: ps) = false) as Hswf.
          {
            destruct (starts_with (x :: xs) (p :: ps)) eqn:Hsw; [| reflexivity].
            exfalso.
            pose proof (Hstarts_with_len (x :: xs) (p :: ps) Hsw).
            simpl in *. lia.
          }
          rewrite Hswf.
          apply IH; simpl in *; lia.
    }
    assert (Hi : i = n - m + 1) by lia.
    subst i.
    unfold problem_18_spec, overlapping_occurrence_count.
    destruct sub0 as [|a ps].
    { simpl in H1, H2. lia. }
    simpl.
    rewrite <- H13.
    rewrite Hcount_zero_short.
    + lia.
    + simpl. lia.
    + rewrite Zlength_sublist; lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  subst retval retval_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (str0 ++ 0 :: nil)).
    cancel (CharArray.full substring_pre (m + 1) (sub0 ++ 0 :: nil)).
  - dump_pre_spatial.
    assert (Hcount_zero_short :
      forall text pattern,
        0 < Zlength pattern ->
        Zlength text < Zlength pattern ->
        count_matches_on_suffixes text pattern = 0).
    {
      assert (Hstarts_with_len :
        forall text pattern,
          starts_with text pattern = true ->
          Zlength pattern <= Zlength text).
      {
        induction pattern as [|p ps IH]; intros text Hsw.
        - simpl. lia.
        - destruct text as [|x xs].
          + discriminate.
          + simpl in Hsw.
            apply andb_true_iff in Hsw as [_ Hsw].
            simpl.
            specialize (IH xs Hsw).
            lia.
      }
      induction text as [|x xs IH]; intros pattern Hpat Hlt.
      - reflexivity.
      - destruct pattern as [|p ps].
        + simpl in Hpat. lia.
        + simpl.
          assert (starts_with (x :: xs) (p :: ps) = false) as Hswf.
          {
            destruct (starts_with (x :: xs) (p :: ps)) eqn:Hsw; [| reflexivity].
            exfalso.
            pose proof (Hstarts_with_len (x :: xs) (p :: ps) Hsw).
            simpl in *. lia.
          }
          rewrite Hswf.
          apply IH; simpl in *; lia.
    }
    unfold problem_18_spec, overlapping_occurrence_count.
    destruct sub0 as [|a ps].
    { simpl in H11, H0. lia. }
    simpl.
    rewrite Hcount_zero_short.
    + reflexivity.
    + simpl. lia.
    + lia.
Qed.
