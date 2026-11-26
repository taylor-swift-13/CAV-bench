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
From SimpleC.EE.CAV.verify_20260711_19020216061_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

(* ----- Helper lemmas: mathematical properties of prefix maxima ----- *)

Lemma list_int_range_Znth : forall lv i,
  list_int_range lv -> 0 <= i < Zlength lv ->
  INT_MIN <= Znth i lv 0 <= INT_MAX.
Proof.
  intros lv i Hr Hi.
  unfold list_int_range in Hr.
  unfold Znth.
  apply Hr.
  rewrite Nat2Z.inj_lt.
  rewrite Z2Nat.id by lia.
  rewrite <- Zlength_correct.
  lia.
Qed.

Lemma prefix_max_at_0_eq : forall lv m,
  Znth 0 lv 0 = m -> prefix_max_at lv 0 m.
Proof.
  intros lv m Hm.
  unfold prefix_max_at. split.
  - intros j Hj. assert (j = 0) by lia. subst j. lia.
  - exists 0. split; [lia | exact Hm].
Qed.

Lemma prefix_max_at_extend_keep : forall lv i m,
  0 < i -> prefix_max_at lv (i - 1) m -> Znth i lv 0 <= m ->
  prefix_max_at lv i m.
Proof.
  intros lv i m Hi Hpm Hle.
  unfold prefix_max_at in *.
  destruct Hpm as [Hub Hex].
  split.
  - intros j Hj. destruct (Z.eq_dec j i) as [Ej | Ej].
    + subst j. exact Hle.
    + apply Hub. lia.
  - destruct Hex as [j [Hjr Hje]]. exists j. split; [lia | exact Hje].
Qed.

Lemma prefix_max_at_extend_new : forall lv i m,
  0 < i -> prefix_max_at lv (i - 1) m -> m < Znth i lv 0 ->
  prefix_max_at lv i (Znth i lv 0).
Proof.
  intros lv i m Hi Hpm Hlt.
  unfold prefix_max_at in *.
  destruct Hpm as [Hub Hex].
  split.
  - intros j Hj. destruct (Z.eq_dec j i) as [Ej | Ej].
    + subst j. lia.
    + assert (Znth j lv 0 <= m) by (apply Hub; lia). lia.
  - exists i. split; [lia | reflexivity].
Qed.

(* ----- VC proofs ----- *)

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  subst numbers_pre numbers_size_pre out_pre out_size_pre.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first
      [ lia
      | assumption
      | reflexivity
      | (intros ?; reflexivity)
      | (intros ?; exfalso; lia)
      | (intros ? ?; exfalso; lia) ].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv). Intros_p Hlvlen.
  prop_apply (IntArray.seg_Zlength out0 0 (i + 1) (app out_l_2 (cons max nil))). Intros_p Hseg.
  assert (Hlen : Zlength out_l_2 = i)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hseg; lia).
  assert (Hpm : prefix_max_at lv i max).
  {
    destruct (Z.eq_dec i 0) as [Ei | Ei].
    - subst i.
      assert (Emin : max = INT_MIN) by (apply H10; reflexivity).
      apply prefix_max_at_0_eq.
      assert (Hr : INT_MIN <= Znth 0 lv 0 <= INT_MAX)
        by (apply list_int_range_Znth; [exact H7 | rewrite Hlvlen; lia]).
      lia.
    - apply (prefix_max_at_extend_keep lv i max).
      + lia.
      + apply H11; lia.
      + exact H.
  }
  Exists (app out_l_2 (cons max nil)).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first
      [ lia
      | assumption
      | (intros ?; replace (i + 1 - 1) with i by lia; exact Hpm)
      | (intros k Hk; destruct (Z_lt_ge_dec k i) as [Hlt | Hge];
          [ rewrite app_Znth1 by lia; apply H12; lia
          | assert (k = i) by lia; subst k; rewrite app_Znth2 by lia;
            rewrite Hlen; rewrite Z.sub_diag; exact Hpm ]) ].
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv). Intros_p Hlvlen.
  prop_apply (IntArray.seg_Zlength out0 0 (i + 1) (app out_l_2 (cons (Znth i lv 0) nil))). Intros_p Hseg.
  assert (Hlen : Zlength out_l_2 = i)
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hseg; lia).
  assert (Hr : INT_MIN <= Znth i lv 0 <= INT_MAX)
    by (apply list_int_range_Znth; [exact H7 | rewrite Hlvlen; lia]).
  assert (Hpm : prefix_max_at lv i (Znth i lv 0)).
  {
    destruct (Z.eq_dec i 0) as [Ei | Ei].
    - subst i. apply prefix_max_at_0_eq. reflexivity.
    - apply (prefix_max_at_extend_new lv i max).
      + lia.
      + apply H11; lia.
      + lia.
  }
  Exists (app out_l_2 (cons (Znth i lv 0) nil)).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first
      [ lia
      | assumption
      | (intros ?; replace (i + 1 - 1) with i by lia; exact Hpm)
      | (intros k Hk; destruct (Z_lt_ge_dec k i) as [Hlt | Hge];
          [ rewrite app_Znth1 by lia; apply H12; lia
          | assert (k = i) by lia; subst k; rewrite app_Znth2 by lia;
            rewrite Hlen; rewrite Z.sub_diag; exact Hpm ]) ].
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv). Intros_p Hlvlen.
  prop_apply (IntArray.seg_Zlength out0 0 i out_l). Intros_p Hseg.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  subst out_size0.
  Exists out_l.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out0 0 numbers_size0 out_l).
  replace (out0 + 0 * sizeof ( INT )) with out0 by lia.
  replace (numbers_size0 - 0) with numbers_size0 by lia.
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first
      [ reflexivity
      | assumption
      | (unfold problem_9_spec; split;
          [ lia | intros j Hj; apply H11; lia ]) ].
Qed.
