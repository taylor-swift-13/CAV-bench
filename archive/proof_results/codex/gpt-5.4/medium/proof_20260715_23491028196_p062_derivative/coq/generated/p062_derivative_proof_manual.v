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
From SimpleC.EE.CAV.proof_20260715_23491028196_p062_derivative Require Import p062_derivative_goal.
From SimpleC.EE.CAV.proof_20260715_23491028196_p062_derivative Require Import p062_derivative_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p062_derivative.
Local Open Scope sac.

Lemma proof_of_derivative_safety_wit_4_split_goal_1 : derivative_safety_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_derivative_safety_wit_4_split_goal_2 : derivative_safety_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_derivative_safety_wit_4 : derivative_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH6 as [_ Hrange].
    pose proof (Hrange i ltac:(lia)) as Hi.
    lia.
  - dump_pre_spatial.
    destruct PreH6 as [_ Hrange].
    pose proof (Hrange i ltac:(lia)) as Hi.
    lia.
Qed.

Lemma proof_of_derivative_entail_wit_1 : derivative_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre (xs_size_pre - 1)).
  replace (1 - 1) with 0 by lia.
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - cancel.
  - entailer!.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  pre_process.
  Exists (app output_2 (cons (i * Znth i input 0) nil)).
  replace (i - 1 + 1) with i by lia.
  replace (i + 1 - 1) with i by lia.
  split_pure_spatial.
  - cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.seg out_pre 0 i (app output_2 (cons (i * Znth i input 0) nil))).
    cancel (IntArray.undef_seg out_pre i (xs_size_pre - 1)).
  - entailer!.
    + unfold problem_62_prefix_z in *.
      change (output_2 +:: (i * Znth i input 0))
        with (output_2 ++ (i * Znth i input 0) :: nil).
      subst output_2.
      assert (Hlen_tl : Zlength (tl input) = xs_size_pre - 1).
      {
        destruct PreH6 as [Hnz _].
        destruct input as [|x xs].
        { contradiction. }
        simpl.
        rewrite Zlength_cons in PreH5.
        lia.
      }
      assert (Hsplit :
        firstn (Z.to_nat i) (tl input) =
        firstn (Z.to_nat (i - 1)) (tl input) ++
        cons (Znth (i - 1) (tl input) 0) nil).
      {
        change (firstn (Z.to_nat i) (tl input))
          with (sublist 0 i (tl input)).
        change (firstn (Z.to_nat (i - 1)) (tl input))
          with (sublist 0 (i - 1) (tl input)).
        rewrite (sublist_split 0 i (i - 1) (tl input)) by lia.
        replace (sublist (i - 1) i (tl input))
          with (sublist (i - 1) ((i - 1) + 1) (tl input)) by (f_equal; lia).
        rewrite (sublist_single 0 (i - 1) (tl input)) by lia.
        reflexivity.
      }
      assert (Hderivative_snoc :
        forall xs k x,
          derivative_from_62 k (xs ++ cons x nil) =
          app (derivative_from_62 k xs) (cons ((k + Zlength xs) * x) nil)).
      {
        induction xs as [|a xs IH]; intros k x0.
        - simpl. rewrite Z.add_0_r. reflexivity.
        - simpl.
          rewrite IH.
          rewrite Zlength_cons.
          replace (k + Z.succ (Zlength xs)) with (k + 1 + Zlength xs) by lia.
          reflexivity.
      }
      replace (i + 1 - 1) with i by lia.
      rewrite Hsplit.
      rewrite Hderivative_snoc.
      f_equal.
      assert (Hlen_prefix :
        Zlength (firstn (Z.to_nat (i - 1)) (tl input)) = i - 1).
      {
        rewrite Zlength_correct.
        rewrite length_firstn.
        rewrite Zlength_correct in Hlen_tl.
        lia.
      }
      assert (Hnth_tl : Znth (i - 1) (tl input) 0 = Znth i input 0).
      {
        destruct PreH6 as [Hnz _].
        destruct input as [|x xs].
        { contradiction. }
        simpl.
        rewrite Znth_cons by lia.
        reflexivity.
      }
      rewrite Hlen_prefix.
      rewrite Hnth_tl.
      f_equal.
      ring.
    + rewrite (Zlength_app_cons output_2 (i * Znth i input 0)).
      rewrite PreH7.
      lia.
Qed.

Lemma proof_of_derivative_return_wit_1_split_goal_1 : derivative_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_derivative_return_wit_1_split_goal_2 : derivative_return_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_derivative_return_wit_1 : derivative_return_wit_1.
Proof.
  pre_process.
  Exists output_2.
  assert (Hi : i = xs_size_pre) by lia.
  subst i.
  rewrite (IntArray.undef_seg_empty out_pre (xs_size_pre - 1)).
  sep_apply_l_atomic (IntArray.seg_to_full out_pre 0 (xs_size_pre - 1) output_2).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  replace (xs_size_pre - 1 - 0) with (xs_size_pre - 1) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial.
      unfold problem_62_spec_z, derivative_62, problem_62_prefix_z in *.
      destruct PreH6 as [Hnz _].
      destruct input as [|x xs].
      { contradiction. }
      simpl in PreH5.
      simpl in *.
      rewrite firstn_all2 in PreH8.
      2: {
        rewrite Zlength_cons in PreH5.
        rewrite Zlength_correct in PreH5.
        lia.
      }
      exact PreH8.
Qed.
