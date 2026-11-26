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
From SimpleC.EE.CAV.verify_20260714_20405520674_p022_filter_integers Require Import p022_filter_integers_goal.
From SimpleC.EE.CAV.verify_20260714_20405520674_p022_filter_integers Require Import p022_filter_integers_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

Lemma proof_of_filter_integers_entail_wit_1_split_goal_1 : filter_integers_entail_wit_1_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_1_split_goal_1.
  intros.
  unfold problem_22_prefix_c.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  exact eq_refl.
Qed.

Lemma proof_of_filter_integers_entail_wit_1_split_goal_2 : filter_integers_entail_wit_1_split_goal_2.
Proof.
  unfold filter_integers_entail_wit_1_split_goal_2.
  intros.
  reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  unfold filter_integers_entail_wit_1.
  right.
  pre_process.
Qed.

Lemma proof_of_filter_integers_entail_wit_3_1_split_goal_1 : filter_integers_entail_wit_3_1_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_3_1_split_goal_1.
  intros.
  unfold problem_22_prefix_c in *.
  subst output_2.
  unfold Znth in PreH1.
  set (n := Z.to_nat i).
  replace (Z.to_nat (i + 1)) with (S n) by (subst n; lia).
  assert (Htags: (n < length tags)%nat).
  { rewrite Zlength_correct in PreH6. lia. }
  assert (Hvals: (n < length values)%nat).
  { rewrite Zlength_correct in PreH7. lia. }
  assert (Hprefix_len_tags: length (firstn n tags) = n).
  { rewrite length_firstn. lia. }
  assert (Hprefix_len_vals: length (firstn n values) = n).
  { rewrite length_firstn. lia. }
  assert (Htags_split: firstn (S n) tags = firstn n tags ++ nth n tags 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n tags Htags) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_tags; lia).
    replace (S n - length (firstn n tags))%nat with 1%nat by (rewrite Hprefix_len_tags; lia).
    simpl.
    reflexivity.
  }
  assert (Hvals_split: firstn (S n) values = firstn n values ++ nth n values 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n values Hvals) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_vals; lia).
    replace (S n - length (firstn n values))%nat with 1%nat by (rewrite Hprefix_len_vals; lia).
    simpl.
    reflexivity.
  }
  rewrite Htags_split.
  rewrite Hvals_split.
  assert (Happend:
    forall ts vs x,
      length ts = length vs ->
      x = 0 ->
      filter_integer_payloads (ts ++ x :: nil) (vs ++ Znth i values 0 :: nil) =
      filter_integer_payloads ts vs ++ Znth i values 0 :: nil).
  {
    induction ts as [|t ts IH]; intros vs x Hlen Hx.
    - destruct vs; simpl in *; try discriminate.
      subst x. simpl. reflexivity.
    - destruct vs as [|v vs]; simpl in Hlen; try discriminate.
      inversion Hlen; subst.
      simpl.
      destruct (Z.eqb t 0); simpl; rewrite IH by auto; reflexivity.
  }
  symmetry.
  apply (Happend (firstn n tags) (firstn n values) (nth n tags 0)).
  - rewrite Hprefix_len_tags, Hprefix_len_vals. reflexivity.
  - exact PreH1.
Qed.

Lemma proof_of_filter_integers_entail_wit_3_1_split_goal_2 : filter_integers_entail_wit_3_1_split_goal_2.
Proof.
  unfold filter_integers_entail_wit_3_1_split_goal_2.
  intros.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  rewrite PreH13.
  lia.
Qed.

Lemma proof_of_filter_integers_entail_wit_3_1 : filter_integers_entail_wit_3_1.
Proof.
  unfold filter_integers_entail_wit_3_1.
  right.
  pre_process.
  entailer!.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH13.
    lia.
  - unfold problem_22_prefix_c in *.
    subst output_2.
    unfold Znth in PreH1.
    set (n := Z.to_nat i).
    replace (Z.to_nat (i + 1)) with (S n) by (subst n; lia).
    assert (Htags: (n < length tags)%nat).
    { rewrite Zlength_correct in PreH6. lia. }
    assert (Hvals: (n < length values)%nat).
    { rewrite Zlength_correct in PreH7. lia. }
    assert (Hprefix_len_tags: length (firstn n tags) = n).
    { rewrite length_firstn. lia. }
    assert (Hprefix_len_vals: length (firstn n values) = n).
    { rewrite length_firstn. lia. }
    assert (Htags_split: firstn (S n) tags = firstn n tags ++ nth n tags 0 :: nil).
    {
      rewrite (firstn_skipSn 0 n tags Htags) at 1.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite Hprefix_len_tags; lia).
      replace (S n - length (firstn n tags))%nat with 1%nat by (rewrite Hprefix_len_tags; lia).
      simpl.
      reflexivity.
    }
    assert (Hvals_split: firstn (S n) values = firstn n values ++ nth n values 0 :: nil).
    {
      rewrite (firstn_skipSn 0 n values Hvals) at 1.
      rewrite firstn_app.
      rewrite firstn_all2 by (rewrite Hprefix_len_vals; lia).
      replace (S n - length (firstn n values))%nat with 1%nat by (rewrite Hprefix_len_vals; lia).
      simpl.
      reflexivity.
    }
    rewrite Htags_split.
    rewrite Hvals_split.
    assert (Happend:
      forall ts vs x,
        length ts = length vs ->
        x = 0 ->
        filter_integer_payloads (ts ++ x :: nil) (vs ++ Znth i values 0 :: nil) =
        filter_integer_payloads ts vs ++ Znth i values 0 :: nil).
    {
      induction ts as [|t ts IH]; intros vs x Hlen Hx.
      - destruct vs; simpl in *; try discriminate.
        subst x. simpl. reflexivity.
      - destruct vs as [|v vs]; simpl in Hlen; try discriminate.
        inversion Hlen; subst.
        simpl.
        destruct (Z.eqb t 0); simpl; rewrite IH by auto; reflexivity.
    }
    symmetry.
    apply (Happend (firstn n tags) (firstn n values) (nth n tags 0)).
    + rewrite Hprefix_len_tags, Hprefix_len_vals. reflexivity.
    + exact PreH1.
Qed.

Lemma proof_of_filter_integers_entail_wit_3_2_split_goal_1 : filter_integers_entail_wit_3_2_split_goal_1.
Proof.
  unfold filter_integers_entail_wit_3_2_split_goal_1.
  intros.
  unfold problem_22_prefix_c in *.
  subst output_2.
  unfold Znth in PreH1.
  set (n := Z.to_nat i).
  replace (Z.to_nat (i + 1)) with (S n) by (subst n; lia).
  assert (Htags: (n < length tags)%nat).
  { rewrite Zlength_correct in PreH6. lia. }
  assert (Hvals: (n < length values)%nat).
  { rewrite Zlength_correct in PreH7. lia. }
  assert (Hprefix_len_tags: length (firstn n tags) = n).
  { rewrite length_firstn. lia. }
  assert (Hprefix_len_vals: length (firstn n values) = n).
  { rewrite length_firstn. lia. }
  assert (Htags_split: firstn (S n) tags = firstn n tags ++ nth n tags 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n tags Htags) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_tags; lia).
    replace (S n - length (firstn n tags))%nat with 1%nat by (rewrite Hprefix_len_tags; lia).
    simpl.
    reflexivity.
  }
  assert (Hvals_split: firstn (S n) values = firstn n values ++ nth n values 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n values Hvals) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_vals; lia).
    replace (S n - length (firstn n values))%nat with 1%nat by (rewrite Hprefix_len_vals; lia).
    simpl.
    reflexivity.
  }
  rewrite Htags_split.
  rewrite Hvals_split.
  assert (Happend:
    forall ts vs x y,
      length ts = length vs ->
      x <> 0 ->
      filter_integer_payloads (ts ++ x :: nil) (vs ++ y :: nil) =
      filter_integer_payloads ts vs).
  {
    induction ts as [|t ts IH]; intros vs x y Hlen Hneq.
    - destruct vs; simpl in *; try discriminate.
      destruct (Z.eqb x 0) eqn:Hx; [apply Z.eqb_eq in Hx; contradiction|reflexivity].
    - destruct vs as [|v vs]; simpl in Hlen; try discriminate.
      inversion Hlen; subst.
      simpl.
      destruct (Z.eqb t 0); simpl; rewrite IH by auto; reflexivity.
  }
  symmetry.
  apply (Happend (firstn n tags) (firstn n values) (nth n tags 0) (nth n values 0)).
  - rewrite Hprefix_len_tags, Hprefix_len_vals. reflexivity.
  - exact PreH1.
Qed.

Lemma proof_of_filter_integers_entail_wit_3_2 : filter_integers_entail_wit_3_2.
Proof.
  unfold filter_integers_entail_wit_3_2.
  right.
  pre_process.
  entailer!.
  unfold problem_22_prefix_c in *.
  subst output_2.
  unfold Znth in PreH1.
  set (n := Z.to_nat i).
  replace (Z.to_nat (i + 1)) with (S n) by (subst n; lia).
  assert (Htags: (n < length tags)%nat).
  { rewrite Zlength_correct in PreH6. lia. }
  assert (Hvals: (n < length values)%nat).
  { rewrite Zlength_correct in PreH7. lia. }
  assert (Hprefix_len_tags: length (firstn n tags) = n).
  { rewrite length_firstn. lia. }
  assert (Hprefix_len_vals: length (firstn n values) = n).
  { rewrite length_firstn. lia. }
  assert (Htags_split: firstn (S n) tags = firstn n tags ++ nth n tags 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n tags Htags) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_tags; lia).
    replace (S n - length (firstn n tags))%nat with 1%nat by (rewrite Hprefix_len_tags; lia).
    simpl.
    reflexivity.
  }
  assert (Hvals_split: firstn (S n) values = firstn n values ++ nth n values 0 :: nil).
  {
    rewrite (firstn_skipSn 0 n values Hvals) at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite Hprefix_len_vals; lia).
    replace (S n - length (firstn n values))%nat with 1%nat by (rewrite Hprefix_len_vals; lia).
    simpl.
    reflexivity.
  }
  rewrite Htags_split.
  rewrite Hvals_split.
  assert (Happend:
    forall ts vs x y,
      length ts = length vs ->
      x <> 0 ->
      filter_integer_payloads (ts ++ x :: nil) (vs ++ y :: nil) =
      filter_integer_payloads ts vs).
  {
    induction ts as [|t ts IH]; intros vs x y Hlen Hneq.
    - destruct vs; simpl in *; try discriminate.
      destruct (Z.eqb x 0) eqn:Hx; [apply Z.eqb_eq in Hx; contradiction|reflexivity].
    - destruct vs as [|v vs]; simpl in Hlen; try discriminate.
      inversion Hlen; subst.
      simpl.
      destruct (Z.eqb t 0); simpl; rewrite IH by auto; reflexivity.
  }
  symmetry.
  apply (Happend (firstn n tags) (firstn n values) (nth n tags 0) (nth n values 0)).
  - rewrite Hprefix_len_tags, Hprefix_len_vals. reflexivity.
  - exact PreH1.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  unfold filter_integers_return_wit_1.
  right.
  intros.
  exists output_2.
  exists output_size.
  exists data_2.
  unfold andp, coq_prop.
  cbn.
  repeat split.
  - exact PreH2.
  - exact PreH3.
  - exact PreH11.
  - lia.
  - exact PreH13.
  - unfold problem_22_spec_c, problem_22_prefix_c in *.
    assert (Hi: i = values_size_pre) by lia.
    subst i.
    rewrite Zlength_correct in PreH6.
    assert (Hlen_tags: (length tags <= Z.to_nat values_size_pre)%nat) by lia.
    rewrite firstn_all2 in PreH14 by exact Hlen_tags.
    rewrite Zlength_correct in PreH7.
    assert (Hlen_values: (length values <= Z.to_nat values_size_pre)%nat) by lia.
    rewrite firstn_all2 in PreH14 by exact Hlen_values.
    exact PreH14.
  - exact H.
Qed.
