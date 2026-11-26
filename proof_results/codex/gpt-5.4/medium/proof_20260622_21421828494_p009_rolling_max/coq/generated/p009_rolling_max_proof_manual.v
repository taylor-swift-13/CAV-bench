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
From SimpleC.EE.CAV.proof_20260622_21421828494_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre out_pre out_size_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel ((( &( "numbers" ) )) # Ptr  |-> numbers0).
    cancel ((( &( "numbers_size" ) )) # Int  |-> numbers_size0).
    cancel ((( &( "out" ) )) # Ptr  |-> out0).
    cancel ((( &( "out_size" ) )) # Int  |-> out_size0).
    cancel (IntArray.undef_seg out0 0 out_size0).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_length numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hbound : i + 1 <= Zlength lv).
  { rewrite Zlength_correct. lia. }
  assert (HiZ : 0 <= i < Zlength lv).
  { rewrite Zlength_correct. lia. }
  assert (Hsingle :
    sublist 0 (i + 1) lv = sublist 0 i lv ++ Znth i lv 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i lv) by (rewrite Zlength_correct in *; lia).
    rewrite (sublist_single 0 i lv).
    2: { exact HiZ. }
    reflexivity.
  }
  assert (Hrun :
    max = running_max_val (-2147483648) (sublist 0 (i + 1) lv)).
  {
    rewrite H5.
    rewrite Hsingle.
    rewrite H5 in H.
    assert (Haux : forall mx l x,
      x <= running_max_val mx l ->
      running_max_val mx l = running_max_val mx (l ++ x :: nil)).
    {
      intros mx l.
      revert mx.
      induction l as [| a tl IH]; intros mx x Hle; simpl in *.
      - rewrite Z.max_l by lia. reflexivity.
      - remember (Z.max mx a) as m eqn:Hm.
        simpl.
        apply (IH m).
        exact Hle.
    }
    apply Haux.
    lia.
  }
  assert (Hroll :
    rolling_max_f (-2147483648) (sublist 0 i lv) ++ max :: nil =
    rolling_max_f (-2147483648) (sublist 0 (i + 1) lv)).
  {
    rewrite H5.
    rewrite Hsingle.
    rewrite H5 in H.
    assert (Haux : forall mx l x,
      x <= running_max_val mx l ->
      rolling_max_f mx l ++ running_max_val mx l :: nil =
      rolling_max_f mx (l ++ x :: nil)).
    {
      intros mx l.
      revert mx.
      induction l as [| a tl IH]; intros mx x Hle; simpl in *.
      - rewrite Z.max_l by lia. reflexivity.
      - remember (Z.max mx a) as m eqn:Hm.
        simpl.
        f_equal.
        apply (IH m).
        exact Hle.
    }
    apply Haux.
    lia.
  }
  rewrite Hroll.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.seg out0 0 (i + 1)
      (rolling_max_f (-2147483648) (sublist 0 (i + 1) lv))).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hrun.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_length numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hbound : i + 1 <= Zlength lv).
  { rewrite Zlength_correct. lia. }
  assert (HiZ : 0 <= i < Zlength lv).
  { rewrite Zlength_correct. lia. }
  assert (Hsingle :
    sublist 0 (i + 1) lv = sublist 0 i lv ++ Znth i lv 0 :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i lv) by (rewrite Zlength_correct in *; lia).
    rewrite (sublist_single 0 i lv).
    2: { exact HiZ. }
    reflexivity.
  }
  assert (Hrun :
    Znth i lv 0 = running_max_val (-2147483648) (sublist 0 (i + 1) lv)).
  {
    rewrite Hsingle.
    rewrite H5 in H.
    assert (Haux : forall mx l x,
      running_max_val mx l < x ->
      x = running_max_val mx (l ++ x :: nil)).
    {
      intros mx l.
      revert mx.
      induction l as [| a tl IH]; intros mx x Hgt; simpl in *.
      - rewrite Z.max_r by lia. reflexivity.
      - remember (Z.max mx a) as m eqn:Hm.
        simpl.
        apply (IH m).
        exact Hgt.
    }
    apply Haux.
    lia.
  }
  assert (Hroll :
    rolling_max_f (-2147483648) (sublist 0 i lv) ++ Znth i lv 0 :: nil =
    rolling_max_f (-2147483648) (sublist 0 (i + 1) lv)).
  {
    rewrite Hsingle.
    rewrite H5 in H.
    assert (Haux : forall mx l x,
      running_max_val mx l < x ->
      rolling_max_f mx l ++ x :: nil =
      rolling_max_f mx (l ++ x :: nil)).
    {
      intros mx l.
      revert mx.
      induction l as [| a tl IH]; intros mx x Hgt; simpl in *.
      - rewrite Z.max_r by lia. reflexivity.
      - remember (Z.max mx a) as m eqn:Hm.
        simpl.
        f_equal.
        apply (IH m).
        exact Hgt.
    }
    apply Haux.
    lia.
  }
  rewrite Hroll.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.seg out0 0 (i + 1)
      (rolling_max_f (-2147483648) (sublist 0 (i + 1) lv))).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hrun.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_length numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  Exists (rolling_max_f INT_MIN lv).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out0 0 out_size0 (rolling_max_f INT_MIN (sublist 0 out_size0 lv))).
  replace (out0 + 0 * sizeof (INT)) with out0 by lia.
  replace (out_size0 - 0) with out_size0 by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 out_size0 (rolling_max_f INT_MIN (sublist 0 out_size0 lv))).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact I.
    + dump_pre_spatial.
      unfold problem_9_spec, prefix_max_at.
      split.
      * rewrite <- H0.
        rewrite sublist_one_to_length by lia.
        rewrite Zlength_correct.
        reflexivity.
      * intros idx Hidx.
        rewrite sublist_one_to_length in H4 by lia.
        rewrite H4.
        split.
        -- intros j Hj.
           assert (Hrange : INT_MIN <= Znth j lv 0 <= INT_MAX).
           { apply H1. rewrite <- Hlen. lia. }
           clear H1.
           induction idx using Z.peano_ind.
           ++ simpl. lia.
           ++ assert (0 <= idx) by lia.
              rewrite <- H3 in *.
              simpl.
              destruct (Z_lt_ge_dec (Znth idx lv 0) (running_max_val INT_MIN (sublist 0 idx lv))).
              ** apply IHidx; lia.
              ** lia.
        -- exists idx.
           split; [lia|].
           rewrite <- H4.
           clear H2 H3 H4 H5 H6 H7 H8 H9.
           induction idx using Z.peano_ind.
           ++ simpl. reflexivity.
           ++ assert (0 <= idx) by lia.
              simpl.
              destruct (Z_lt_ge_dec (Znth idx lv 0) (running_max_val INT_MIN (sublist 0 idx lv))); reflexivity.
Qed.
