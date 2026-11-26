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
From SimpleC.EE.CAV.verify_20260618_12065919670_p009_rolling_max Require Import p009_rolling_max_goal.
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
  Right.
  Exists (@nil Z).
  rewrite IntArray.seg_empty.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre out_size_pre).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; auto; try lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  Exists max_2 (output_l_2 ++ max_2 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int |-> max_2).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ max_2 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k [? ?].
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by lia.
        replace (i - Zlength output_l_2) with 0 by lia.
        rewrite Znth0_cons.
        unfold prefix_max_at.
        match goal with
        | Hprev : prefix_max_at lv (i - 1) max_2 |- _ =>
            destruct Hprev as [Hall [j [Hj Heq]]]
        end.
        split.
        -- intros j0 Hj0.
           destruct (Z.eq_dec j0 i) as [-> | Hji].
           ++ lia.
           ++ specialize (Hall j0 ltac:(lia)).
              lia.
        -- exists j.
           split; [lia|assumption].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hinv : forall k : Z, 0 <= k < i -> prefix_max_at lv k (Znth k output_l_2 0) |- _ =>
            apply Hinv; lia
        end.
    + unfold prefix_max_at.
      match goal with
      | Hprev : prefix_max_at lv (i - 1) max_2 |- _ =>
          destruct Hprev as [Hall [j [Hj Heq]]]
      end.
      split.
      * intros j0 Hj0.
        destruct (Z.eq_dec j0 i) as [-> | Hji].
        -- lia.
        -- specialize (Hall j0 ltac:(lia)).
           lia.
      * exists j.
        split; [lia|assumption].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen_lv.
  Left.
  Exists (output_l_2 ++ INT_MIN :: nil).
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ INT_MIN :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k [? ?].
      assert (k = 0) by lia; subst k.
      rewrite app_Znth2 by lia.
      replace (0 - Zlength output_l_2) with 0 by lia.
      rewrite Znth0_cons.
      unfold prefix_max_at.
      split.
      * intros j ?.
        assert (j = 0) by lia; subst j.
        assert (Znth 0 lv 0 = INT_MIN).
        {
          match goal with
          | Hrange_all : list_int_range lv |- _ => pose proof (Hrange_all O) as Hrange0
          end.
          assert ((0 < length lv)%nat) by (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia).
          match goal with
          | Hnat : (0 < length lv)%nat |- _ => specialize (Hrange0 Hnat)
          end.
          unfold Znth in *; simpl in *.
          match goal with
          | Hi0 : i = 0 |- _ => rewrite Hi0 in H
          end; simpl in H.
          lia.
        }
        lia.
      * exists 0.
        split; [lia|].
        assert (Znth 0 lv 0 = INT_MIN).
        {
          match goal with
          | Hrange_all : list_int_range lv |- _ => pose proof (Hrange_all O) as Hrange0
          end.
          assert ((0 < length lv)%nat) by (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia).
          match goal with
          | Hnat : (0 < length lv)%nat |- _ => specialize (Hrange0 Hnat)
          end.
          unfold Znth in *; simpl in *.
          match goal with
          | Hi0 : i = 0 |- _ => rewrite Hi0 in H
          end; simpl in H.
          lia.
        }
        lia.
    + unfold prefix_max_at.
      split.
      * intros j ?.
        assert (j = 0) by lia; subst j.
        assert (Znth 0 lv 0 = INT_MIN).
        {
          match goal with
          | Hrange_all : list_int_range lv |- _ => pose proof (Hrange_all O) as Hrange0
          end.
          assert ((0 < length lv)%nat) by (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia).
          match goal with
          | Hnat : (0 < length lv)%nat |- _ => specialize (Hrange0 Hnat)
          end.
          unfold Znth in *; simpl in *.
          match goal with
          | Hi0 : i = 0 |- _ => rewrite Hi0 in H
          end; simpl in H.
          lia.
        }
        lia.
      * exists 0.
        split; [lia|].
        assert (Znth 0 lv 0 = INT_MIN).
        {
          match goal with
          | Hrange_all : list_int_range lv |- _ => pose proof (Hrange_all O) as Hrange0
          end.
          assert ((0 < length lv)%nat) by (apply Nat2Z.inj_lt; rewrite <- Zlength_correct; lia).
          match goal with
          | Hnat : (0 < length lv)%nat |- _ => specialize (Hrange0 Hnat)
          end.
          unfold Znth in *; simpl in *.
          match goal with
          | Hi0 : i = 0 |- _ => rewrite Hi0 in H
          end; simpl in H.
          lia.
        }
        lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_3 : p009_rolling_max_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  Exists (Znth i lv 0) (output_l_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int |-> Znth i lv 0).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k [? ?].
      assert (k = 0) by lia; subst k.
      rewrite app_Znth2 by lia.
      replace (0 - Zlength output_l_2) with 0 by lia.
      rewrite Znth0_cons.
      unfold prefix_max_at.
      split.
      * intros j ?.
        assert (j = 0) by lia; subst j.
        replace i with 0 by lia.
        lia.
      * exists 0.
        split; [lia|].
        replace i with 0 by lia.
        reflexivity.
    + unfold prefix_max_at.
      split.
      * intros j ?.
        assert (j = 0) by lia; subst j.
        replace i with 0 by lia.
        lia.
      * exists 0.
        split; [lia|].
        replace i with 0 by lia.
        reflexivity.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_4 : p009_rolling_max_entail_wit_2_4.
Proof.
  pre_process.
  Left.
  Exists (Znth i lv 0) (output_l_2 ++ Znth i lv 0 :: nil).
  split_pure_spatial.
  - cancel ((( &( "max" ) )) # Int |-> Znth i lv 0).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
    cancel (IntArray.seg out_pre 0 (i + 1) (output_l_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (i + 1) out_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + intros k [? ?].
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth2 by lia.
        replace (i - Zlength output_l_2) with 0 by lia.
        rewrite Znth0_cons.
        unfold prefix_max_at.
        split.
        -- intros j Hj.
           destruct (Z.eq_dec j i) as [-> | Hji].
           ++ lia.
           ++ match goal with
              | Hprev : prefix_max_at lv (i - 1) max_2 |- _ =>
                  destruct Hprev as [Hall Hex];
                  specialize (Hall j ltac:(lia));
                  lia
              end.
        -- exists i.
           split; [lia|reflexivity].
      * rewrite app_Znth1 by lia.
        match goal with
        | Hinv : forall k : Z, 0 <= k < i -> prefix_max_at lv k (Znth k output_l_2 0) |- _ =>
            apply Hinv; lia
        end.
    + unfold prefix_max_at.
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [-> | Hji].
        -- lia.
        -- match goal with
           | Hprev : prefix_max_at lv (i - 1) max_2 |- _ =>
               destruct Hprev as [Hall Hex];
               specialize (Hall j ltac:(lia));
               lia
           end.
      * exists i.
        split; [lia|reflexivity].
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  subst numbers0 numbers_size0 out0 out_size0.
  Exists output_l_2.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen_lv.
  replace numbers_size_pre with (Zlength output_l_2) by lia.
  replace out_size_pre with (Zlength output_l_2) by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 (Zlength output_l_2) output_l_2).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  replace (Zlength output_l_2 - 0) with (Zlength output_l_2) by lia.
  split_pure_spatial.
  - cancel (IntArray.full out_pre (Zlength output_l_2) output_l_2).
    cancel (IntArray.full numbers_pre (Zlength output_l_2) lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_9_spec.
    split; [lia|].
    intros k Hk.
    match goal with
    | Hinv : forall k : Z, 0 <= k < Zlength output_l_2 -> prefix_max_at lv k (Znth k output_l_2 0) |- _ =>
        apply Hinv; lia
    end.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_2 : p009_rolling_max_return_wit_2.
Proof.
  pre_process.
  subst numbers0 numbers_size0 out0 out_size0.
  Exists output_l_2.
  assert (Hi_zero : i = 0) by lia.
  subst i.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre lv).
  Intros_p Hlen_lv.
  assert (Hout_nil : output_l_2 = nil) by (apply Zlength_nil_inv; lia).
  subst output_l_2.
  replace out_size_pre with 0 by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 0 (@nil Z)).
  replace (out_pre + 0 * sizeof(INT)) with out_pre by lia.
  replace (0 - 0) with 0 by lia.
  split_pure_spatial.
  - cancel (IntArray.full out_pre 0 (@nil Z)).
    cancel (IntArray.full numbers_pre numbers_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  unfold problem_9_spec.
  split; [rewrite Zlength_nil; lia|].
  intros k Hk.
  rewrite Zlength_nil in Hk.
  lia.
Qed.
