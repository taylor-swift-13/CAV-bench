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
From SimpleC.EE.CAV.verify_20260719_1212205114_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

(* Bridge: list_int_range (stated with nat `nth`) entails the range of any
   Z-indexed access.  Znth is definitionally nth (Z.to_nat j). *)
Lemma list_int_range_Znth : forall (l: list Z) (j: Z),
  list_int_range l -> 0 <= j < Zlength l -> INT_MIN <= Znth j l 0 <= INT_MAX.
Proof.
  intros l j Hlr [Hj1 Hj2].
  unfold list_int_range in Hlr.
  pose proof (Zlength_correct l) as Hlen.
  assert (Hj2' : (Z.to_nat j < length l)%nat).
  { rewrite Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Hlen. lia. }
  specialize (Hlr (Z.to_nat j) Hj2').
  replace (Znth j l 0) with (nth (Z.to_nat j) l 0) by reflexivity.
  exact Hlr.
Qed.

(* For i > 0, branch where Znth i lv 0 <= max : the running max stays max. *)
Lemma prefix_max_at_extend_le : forall (lv: list Z) (i max: Z),
  0 < i -> prefix_max_at lv (i - 1) max -> Znth i lv 0 <= max -> prefix_max_at lv i max.
Proof.
  intros lv i max Hip Hpma Hle.
  unfold prefix_max_at in *.
  destruct Hpma as [Hforall Hexists].
  split.
  - intros j Hj. destruct (Z_lt_ge_dec j i) as [Hji | Hji].
    + apply Hforall. lia.
    + assert (j = i) by lia. subst j. exact Hle.
  - destruct Hexists as [j [Hj1 Hj2]]. exists j. split; [lia | exact Hj2].
Qed.

(* For i > 0, branch where Znth i lv 0 > max : the running max becomes Znth i lv 0. *)
Lemma prefix_max_at_extend_gt : forall (lv: list Z) (i max: Z),
  0 < i -> prefix_max_at lv (i - 1) max -> Znth i lv 0 > max -> prefix_max_at lv i (Znth i lv 0).
Proof.
  intros lv i max Hip Hpma Hgt.
  unfold prefix_max_at in *.
  destruct Hpma as [Hforall Hexists].
  split.
  - intros j Hj. destruct (Z_lt_ge_dec j i) as [Hji | Hji].
    + assert (Hjle : 0 <= j <= i - 1) by lia. specialize (Hforall j Hjle). lia.
    + assert (j = i) by lia. subst j. lia.
  - exists i. split; [lia | lia].
Qed.

(* For i = 0, the first output equals the first input element. *)
Lemma prefix_max_at_base_gt : forall (lv: list Z), prefix_max_at lv 0 (Znth 0 lv 0).
Proof.
  intros lv. unfold prefix_max_at. split.
  - intros j Hj. assert (j = 0) by lia. subst j. lia.
  - exists 0. split; [lia | lia].
Qed.

(* For i = 0, branch where Znth 0 lv 0 <= max (= INT_MIN): needs the range
   hypothesis to force Znth 0 lv 0 = INT_MIN = max. *)
Lemma prefix_max_at_base_le : forall (lv: list Z) (max: Z),
  list_int_range lv -> 0 < Zlength lv -> Znth 0 lv 0 <= max -> max = INT_MIN -> prefix_max_at lv 0 max.
Proof.
  intros lv max Hlr Hlen Hle Hmax.
  assert (Hr : INT_MIN <= Znth 0 lv 0 <= INT_MAX).
  { apply (list_int_range_Znth lv 0 Hlr). split; [lia | exact Hlen]. }
  unfold prefix_max_at. split.
  - intros j Hj. assert (j = 0) by lia. subst j. exact Hle.
  - exists 0. split; [lia | ]. rewrite Hmax. lia.
Qed.

(* ===================== entail_wit_1 : loop entry ===================== *)
Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite H, H0, H1, H2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - cancel (&("numbers") # Ptr |-> numbers0).
    cancel (&("numbers_size") # Int |-> numbers_size0).
    cancel (&("out") # Ptr |-> out0).
    cancel (&("out_size") # Int |-> out_size0).
    cancel (IntArray.undef_seg out0 0 out_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. intros k [Hk1 Hk2]. exfalso. lia.
    + dump_pre_spatial. intros Heq. reflexivity.
    + dump_pre_spatial. intros Hf. exfalso. lia.
    + dump_pre_spatial. reflexivity.
Qed.

(* ===================== entail_wit_2_1 : step, Znth i lv 0 <= max ===================== *)
Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen_lv.
  Exists (l_out_2 ++ (max :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg out0 0 (i + 1) (l_out_2 ++ max :: nil)).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia. apply H8. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia. rewrite H7. rewrite Z.sub_diag. simpl.
        destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
        -- rewrite Hi0 in *. eapply prefix_max_at_base_le.
           ++ exact H4.
           ++ lia.
           ++ exact H.
           ++ apply H9; reflexivity.
        -- eapply prefix_max_at_extend_le.
           ++ lia.
           ++ assert (Hip : 0 < i) by lia.
              assert (Hmax' : max = Znth (i - 1) l_out_2 0) by exact (H10 Hip).
              assert (Hpma : prefix_max_at lv (i - 1) (Znth (i - 1) l_out_2 0)) by (apply H8; lia).
              rewrite Hmax'. exact Hpma.
           ++ exact H.
    + dump_pre_spatial. intros Hi1. exfalso. lia.
    + dump_pre_spatial. intros Hi1.
      replace ((i + 1) - 1) with i by lia.
      rewrite app_Znth2 by lia. rewrite H7. rewrite Z.sub_diag. simpl. reflexivity.
Qed.

(* ===================== entail_wit_2_2 : step, Znth i lv 0 > max ===================== *)
Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  Exists (l_out_2 ++ (Znth i lv 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg out0 0 (i + 1) (l_out_2 ++ Znth i lv 0 :: nil)).
    cancel (IntArray.undef_seg out0 (i + 1) out_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia. apply H8. lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia. rewrite H7. rewrite Z.sub_diag.
        change (Znth 0 (Znth i lv 0 :: nil) 0) with (Znth i lv 0).
        destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
        -- rewrite Hi0 in *. exact (prefix_max_at_base_gt lv).
        -- apply (prefix_max_at_extend_gt lv i max).
           ++ lia.
           ++ assert (Hip : 0 < i) by lia.
              assert (Hmax' : max = Znth (i - 1) l_out_2 0) by exact (H10 Hip).
              assert (Hpma : prefix_max_at lv (i - 1) (Znth (i - 1) l_out_2 0)) by (apply H8; lia).
              rewrite Hmax'. exact Hpma.
           ++ exact H.
    + dump_pre_spatial. intros Hi1. exfalso. lia.
    + dump_pre_spatial. intros Hi1.
      replace ((i + 1) - 1) with i by lia.
      rewrite app_Znth2 by lia. rewrite H7. rewrite Z.sub_diag. simpl. reflexivity.
Qed.

(* ===================== return_wit_1 : loop exit / function postcondition ===================== *)
Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  Exists l_out.
  assert (Hi : i = numbers_size0) by lia.
  rewrite Hi.
  split_pure_spatial.
  - rewrite H2.
    rewrite (IntArray.undef_seg_empty out0 numbers_size0).
    sep_apply (IntArray.seg_to_full out0 0 numbers_size0 l_out).
    replace (out0 + 0 * sizeof ( INT )) with out0 by lia.
    replace (numbers_size0 - 0) with numbers_size0 by lia.
    cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 numbers_size0 l_out).
  - split_pures; dump_pre_spatial; try reflexivity;
      try (unfold problem_9_pre; exact I);
      try (unfold problem_9_spec; split; [ lia | intros k0 Hk0; apply H7; lia ]).
Qed.
