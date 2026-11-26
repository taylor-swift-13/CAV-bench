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
From SimpleC.EE.CAV.verify_20260618_13003125813_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.
Import ListNotations.

Lemma sublist_0_0_nil_local {A: Type} : forall (l: list A), sublist 0 0 l = nil.
Proof.
  intros. unfold sublist. simpl. reflexivity.
Qed.

Lemma running_max_val_app_local : forall mx l1 l2,
  running_max_val mx (l1 ++ l2) = running_max_val (running_max_val mx l1) l2.
Proof.
  intros mx l1; revert mx.
  induction l1 as [|x xs IH]; intros mx l2; simpl; auto.
Qed.

Lemma rolling_max_f_app_local : forall mx l1 l2,
  rolling_max_f mx (l1 ++ l2) =
  rolling_max_f mx l1 ++ rolling_max_f (running_max_val mx l1) l2.
Proof.
  intros mx l1; revert mx.
  induction l1 as [|x xs IH]; intros mx l2; simpl; auto.
  rewrite IH. reflexivity.
Qed.

Lemma rolling_step_le_local : forall mx l i,
  0 <= i -> i < Zlength l ->
  Znth i l 0 <= running_max_val mx (sublist 0 i l) ->
  running_max_val mx (sublist 0 i l) =
  running_max_val mx (sublist 0 (i + 1) l) /\
  rolling_max_f mx (sublist 0 (i + 1) l) =
  rolling_max_f mx (sublist 0 i l) ++ running_max_val mx (sublist 0 i l) :: nil.
Proof.
  intros mx l i Hi Hilen Hle.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite running_max_val_app_local.
  rewrite rolling_max_f_app_local.
  simpl.
  replace (Z.max (running_max_val mx (sublist 0 i l)) (Znth i l 0))
    with (running_max_val mx (sublist 0 i l)) by lia.
  split; reflexivity.
Qed.

Lemma rolling_step_gt_local : forall mx l i,
  0 <= i -> i < Zlength l ->
  running_max_val mx (sublist 0 i l) < Znth i l 0 ->
  Znth i l 0 = running_max_val mx (sublist 0 (i + 1) l) /\
  rolling_max_f mx (sublist 0 (i + 1) l) =
  rolling_max_f mx (sublist 0 i l) ++ Znth i l 0 :: nil.
Proof.
  intros mx l i Hi Hilen Hgt.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite running_max_val_app_local.
  rewrite rolling_max_f_app_local.
  simpl.
  replace (Z.max (running_max_val mx (sublist 0 i l)) (Znth i l 0))
    with (Znth i l 0) by lia.
  split; reflexivity.
Qed.

Lemma list_int_range_Znth_local : forall l i,
  list_int_range l -> 0 <= i < Zlength l -> INT_MIN <= Znth i l 0 <= INT_MAX.
Proof.
  intros l i Hrange Hi.
  unfold list_int_range in Hrange.
  unfold Znth.
  destruct (Z.ltb i 0) eqn:Hneg.
  - apply Z.ltb_lt in Hneg; lia.
  - apply Z.ltb_ge in Hneg.
    apply Hrange.
    rewrite Zlength_correct in Hi.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    lia.
Qed.

Definition max_of_init_prefix (init : Z) (l : list Z) (i m : Z) : Prop :=
  init <= m /\
  (forall j, 0 <= j <= i -> Znth j l 0 <= m) /\
  (m = init \/ exists j, 0 <= j <= i /\ Znth j l 0 = m).

Lemma rolling_max_f_init_spec_local : forall init l,
  Zlength (rolling_max_f init l) = Zlength l /\
  forall i, 0 <= i < Zlength l ->
    max_of_init_prefix init l i (Znth i (rolling_max_f init l) 0).
Proof.
  intros init l; revert init.
  induction l as [|x xs IH]; intro init; simpl.
  - split; [reflexivity|]. intros i Hi. rewrite Zlength_nil in Hi. lia.
  - set (m := Z.max init x).
    destruct (IH m) as [IHlen IHspec].
    split.
    + rewrite !Zlength_cons. f_equal. exact IHlen.
    + intros i Hi. unfold max_of_init_prefix.
      rewrite Zlength_cons in Hi.
      destruct (Z.eq_dec i 0) as [Hi0|Hi0].
      * subst i. simpl. subst m.
        split.
        -- apply Z.le_max_l.
        -- split.
           ++ intros j Hj. assert (j = 0) by lia. subst j. simpl. apply Z.le_max_r.
           ++ destruct (Z_le_gt_dec init x) as [Hle|Hgt].
              ** right. exists 0. split; [lia|change (Znth 0 (x :: xs) 0) with x; change (Znth 0 (Z.max init x :: rolling_max_f (Z.max init x) xs) 0) with (Z.max init x); symmetry; apply Z.max_r; lia].
              ** left. apply Z.max_l; lia.
      * assert (Hipos : 0 < i) by lia.
        rewrite Znth_cons by lia.
        replace (i - 1) with (i - 1) by lia.
        specialize (IHspec (i - 1) ltac:(lia)).
        unfold max_of_init_prefix in IHspec.
        destruct IHspec as [IHinit [IHall IHw]].
        split.
        -- subst m. lia.
        -- split.
           ++ intros j Hj.
              destruct (Z.eq_dec j 0) as [Hj0|Hj0].
              ** subst j. simpl. eapply Z.le_trans; [apply Z.le_max_r | exact IHinit].
              ** rewrite Znth_cons by lia.
                 replace (j - 1) with (j - 1) by lia.
                 apply IHall. lia.
           ++ destruct IHw as [Hw|[k [Hk Hval]]].
              ** destruct (Z_le_gt_dec init x) as [Hle|Hgt].
                 --- right. exists 0. split; [lia|change (Znth 0 (x :: xs) 0) with x; rewrite Hw; symmetry; subst m; apply Z.max_r; lia].
                 --- left. rewrite Hw. unfold m. lia.
              ** right. exists (k + 1). split; [lia|].
                 rewrite Znth_cons by lia.
                 replace (k + 1 - 1) with k by lia.
                 exact Hval.
Qed.

Lemma rolling_max_f_spec_local : forall l,
  list_int_range l -> problem_9_spec l (rolling_max_f INT_MIN l).
Proof.
  intros l Hrange.
  destruct (rolling_max_f_init_spec_local INT_MIN l) as [Hlen Hspec].
  unfold problem_9_spec.
  split; [exact Hlen|].
  intros i Hi.
  assert (Hi_l : 0 <= i < Zlength l) by lia.
  specialize (Hspec i Hi_l).
  unfold max_of_init_prefix in Hspec.
  destruct Hspec as [Hinit [Hall Hw]].
  unfold prefix_max_at.
  split.
  - exact Hall.
  - destruct Hw as [Hm|Hex].
    + exists 0. split; [lia|].
      specialize (Hall 0 ltac:(lia)).
      pose proof (list_int_range_Znth_local l 0 Hrange ltac:(lia)) as H0range.
      lia.
    + exact Hex.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite sublist_0_0_nil_local.
  simpl.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.undef_seg out_pre 0 out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try assumption.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlvlen.
  Exists (output_l_2 ++ max :: nil).
  assert (Hle_run : Znth i lv 0 <= running_max_val INT_MIN (sublist 0 i lv)).
  { match goal with
    | Hm : max = running_max_val INT_MIN (sublist 0 i lv) |- _ => rewrite <- Hm
    end; lia. }
  assert (Hstep : running_max_val INT_MIN (sublist 0 i lv) =
                  running_max_val INT_MIN (sublist 0 (i + 1) lv) /\
                  rolling_max_f INT_MIN (sublist 0 (i + 1) lv) =
                  rolling_max_f INT_MIN (sublist 0 i lv) ++ running_max_val INT_MIN (sublist 0 i lv) :: nil).
  { apply rolling_step_le_local; try lia; exact Hle_run. }
  destruct Hstep as [Hmax Hroll].
  rewrite <- Hmax.
  rewrite Hroll.
  match goal with
  | Ho : output_l_2 = rolling_max_f INT_MIN (sublist 0 i lv) |- _ => rewrite <- Ho
  end.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    replace max with (running_max_val INT_MIN (sublist 0 i lv)) by exact H10.
    reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlvlen.
  Exists (output_l_2 ++ Znth i lv 0 :: nil).
  assert (Hrange_i : INT_MIN <= Znth i lv 0 <= INT_MAX).
  { apply list_int_range_Znth_local; auto; lia. }
  assert (Hgt_run : running_max_val INT_MIN (sublist 0 i lv) < Znth i lv 0).
  { match goal with
    | Hm : max = running_max_val INT_MIN (sublist 0 i lv) |- _ => rewrite <- Hm
    end; lia. }
  assert (Hstep : Znth i lv 0 = running_max_val INT_MIN (sublist 0 (i + 1) lv) /\
                  rolling_max_f INT_MIN (sublist 0 (i + 1) lv) =
                  rolling_max_f INT_MIN (sublist 0 i lv) ++ Znth i lv 0 :: nil).
  { apply rolling_step_gt_local; try lia; exact Hgt_run. }
  destruct Hstep as [Hmax Hroll].
  rewrite <- Hmax.
  rewrite Hroll.
  match goal with
  | Ho : output_l_2 = rolling_max_f INT_MIN (sublist 0 i lv) |- _ => rewrite <- Ho
  end.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlvlen.
  Exists output_l_2.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  replace numbers_size_pre with out_size_pre by lia.
  rewrite IntArray.undef_seg_empty.
  match goal with
  | Ho : output_l_2 = rolling_max_f INT_MIN (sublist 0 numbers_size_pre lv) |- _ =>
      rewrite (sublist_self lv numbers_size_pre) in Ho by lia
  end.
  sep_apply (IntArray.seg_to_full out_pre 0 out_size_pre output_l_2).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  replace (out_size_pre - 0) with out_size_pre by lia.
  split_pure_spatial.
  - try subst numbers0; try subst numbers_size0; try subst out0; try subst out_size0.
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.full out_pre out_size_pre output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    subst output_l_2.
    apply rolling_max_f_spec_local.
    assumption.
Qed.
