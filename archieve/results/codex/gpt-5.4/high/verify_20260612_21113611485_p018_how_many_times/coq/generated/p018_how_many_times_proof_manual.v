Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_21113611485_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_entail_wit_1 :
  p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; try assumption; lia).
  dump_pre_spatial.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2 :
  p018_how_many_times_entail_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; try assumption; lia).
  dump_pre_spatial.
  unfold match_progress, match_prefix, mismatch_prefix.
  split; intros Hok.
  - intros k Hk.
    lia.
  - exfalso.
    lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 :
  p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength substring_pre (m + 1) (app sub (cons 0 nil))).
  Intros_p Hlen_sub_full.
  prop_apply (CharArray.full_Zlength str_pre (n + 1) (app l (cons 0 nil))).
  Intros_p Hlen_l_full.
  assert (Hlen_sub : Zlength sub = m).
  {
    rewrite Zlength_app in Hlen_sub_full.
    rewrite Zlength_cons in Hlen_sub_full.
    simpl in Hlen_sub_full.
    lia.
  }
  assert (Hlen_l : Zlength l = n).
  {
    rewrite Zlength_app in Hlen_l_full.
    rewrite Zlength_cons in Hlen_l_full.
    simpl in Hlen_l_full.
    lia.
  }
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; try assumption; lia).
  dump_pre_spatial.
  assert (Hneq_ls : Znth (i + j) l 0 <> Znth j sub 0).
  {
    rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
    rewrite app_Znth1 in H by (rewrite Hlen_sub; lia).
    exact H.
  }
  unfold match_progress, match_prefix, mismatch_prefix.
  split; intros Hok.
  - exfalso.
    lia.
  - exists j.
    split; lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 :
  p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength substring_pre (m + 1) (app sub (cons 0 nil))).
  Intros_p Hlen_sub_full.
  prop_apply (CharArray.full_Zlength str_pre (n + 1) (app l (cons 0 nil))).
  Intros_p Hlen_l_full.
  assert (Hlen_sub : Zlength sub = m).
  {
    rewrite Zlength_app in Hlen_sub_full.
    rewrite Zlength_cons in Hlen_sub_full.
    simpl in Hlen_sub_full.
    lia.
  }
  assert (Hlen_l : Zlength l = n).
  {
    rewrite Zlength_app in Hlen_l_full.
    rewrite Zlength_cons in Hlen_l_full.
    simpl in Hlen_l_full.
    lia.
  }
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try (dump_pre_spatial; try assumption; lia).
  dump_pre_spatial.
  assert (Heq_ls : Znth (i + j) l 0 = Znth j sub 0).
  {
    rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
    rewrite app_Znth1 in H by (rewrite Hlen_sub; lia).
    exact H.
  }
  unfold match_progress, match_prefix, mismatch_prefix in *.
  destruct H17 as [Hok1 Hok0].
  split; intro Hok.
  - specialize (Hok1 Hok).
    intros k Hk.
    destruct (Z_lt_ge_dec k j).
    + apply Hok1.
      lia.
    + assert (k = j) by lia.
      subst k.
      exact Heq_ls.
  - specialize (Hok0 Hok) as [k [Hk Hneq]].
    exists k.
    split; lia.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 :
  p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    subst retval n.
    unfold problem_18_spec, count_matches_upto.
    rewrite H10.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 :
  p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength.
  Intros_p Hlen1.
  Intros_p Hlen2.
  assert (Hlen_l : Zlength l = n).
  {
    rewrite Zlength_app in Hlen1.
    rewrite Zlength_cons in Hlen1.
    simpl in Hlen1.
    lia.
  }
  assert (Hlen_sub : Zlength sub = m).
  {
    rewrite Zlength_app in Hlen2.
    rewrite Zlength_cons in Hlen2.
    simpl in Hlen2.
    lia.
  }
  assert (Hm_gt_n : m > n) by lia.
  repeat (split_pure_spatial || split_pures).
  - cancel.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    unfold problem_18_spec, count_matches_upto.
    rewrite Hlen_l.
    symmetry.
    assert (Hcount_zero :
      forall fuel,
        (forall k, Z.of_nat k < Z.of_nat fuel -> match_at_zb (Z.of_nat k) l sub = false) ->
        count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel; intros Hfalse; simpl.
      - reflexivity.
      - rewrite IHfuel.
        2: {
          intros k Hk.
          apply Hfalse.
          lia.
        }
        specialize (Hfalse fuel ltac:(lia)).
        rewrite Hfalse.
        lia.
    }
    apply Hcount_zero.
    intros k Hk.
    unfold match_at_zb.
    rewrite Hlen_sub, Hlen_l.
    assert (Hltb : Z.ltb 0 m = true) by (apply Z.ltb_lt; lia).
    assert (Hleb : Z.leb (Z.of_nat k + m) n = false) by (apply Z.leb_gt; lia).
    rewrite Hltb, Hleb.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 :
  p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  do 2 prop_apply CharArray.full_Zlength.
  Intros_p Hlen1.
  Intros_p Hlen2.
  assert (Hlen_l : Zlength l = n).
  {
    rewrite Zlength_app in Hlen1.
    rewrite Zlength_cons in Hlen1.
    simpl in Hlen1.
    lia.
  }
  assert (Hlen_sub : Zlength sub = m).
  {
    rewrite Zlength_app in Hlen2.
    rewrite Zlength_cons in Hlen2.
    simpl in Hlen2.
    lia.
  }
  assert (Hm0 : m = 0) by lia.
  repeat (split_pure_spatial || split_pures).
  - cancel.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    assumption.
  - dump_pre_spatial.
    subst retval retval_2 m.
    unfold problem_18_spec, count_matches_upto.
    rewrite Hlen_l.
    symmetry.
    assert (Hcount_zero :
      forall fuel,
        (forall k, Z.of_nat k < Z.of_nat fuel -> match_at_zb (Z.of_nat k) l sub = false) ->
        count_matches_upto_nat fuel l sub = 0).
    {
      induction fuel; intros Hfalse; simpl.
      - reflexivity.
      - rewrite IHfuel.
        2: {
          intros k Hk.
          apply Hfalse.
          lia.
        }
        specialize (Hfalse fuel ltac:(lia)).
        rewrite Hfalse.
        lia.
    }
    apply Hcount_zero.
    intros k Hk.
    unfold match_at_zb.
    rewrite Hlen_sub.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_safety_wit_19 :
  p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_bound :
    forall fuel, 0 <= count_matches_upto_nat fuel l sub <= Z.of_nat fuel).
  {
    induction fuel; simpl.
    - lia.
    - destruct IHfuel as [IHlo IHhi].
      destruct (match_at_zb (Z.of_nat fuel) l sub); lia.
  }
  assert (Hout_bound : 0 <= out <= i).
  {
    subst out.
    unfold count_matches_upto.
    specialize (Hcount_bound (Z.to_nat i)).
    assert (Z.of_nat (Z.to_nat i) = i) by lia.
    lia.
  }
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.
