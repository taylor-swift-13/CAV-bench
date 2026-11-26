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
From SimpleC.EE.CAV.verify_20260718_01443629860_p062_derivative Require Import p062_derivative_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p062_derivative.
Local Open Scope sac.

Lemma proof_of_derivative_safety_wit_4 : derivative_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH5 as [_ Hrange].
    pose proof (Hrange i ltac:(lia)) as Hi.
    lia.
  - dump_pre_spatial.
    destruct PreH5 as [_ Hrange].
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
  - cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.undef_seg out_pre 0 (xs_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold problem_62_prefix_z. simpl. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  pre_process.
  replace ((i - 1) + 1) with i by lia.
  replace ((i + 1) - 1) with i by lia.
  Exists (app prefix_2 ((i * Znth i input 0) :: nil)).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 i (app prefix_2 (i * Znth i input 0 :: nil))).
    cancel (IntArray.undef_seg out_pre i (xs_size_pre - 1)).
    cancel (IntArray.full xs_pre xs_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH6.
      lia.
    + dump_pre_spatial.
      assert (Hderiv_len :
        forall k ys, Zlength (derivative_from_62 k ys) = Zlength ys).
      {
        intros k ys.
        revert k.
        induction ys as [|y ys IH]; intros k; simpl.
        - reflexivity.
        - rewrite Zlength_cons. rewrite Zlength_cons. rewrite IH. reflexivity.
      }
      assert (Hderiv_snoc :
        forall k ys z,
          derivative_from_62 k (ys ++ z :: nil) =
          derivative_from_62 k ys ++ ((k + Zlength ys) * z) :: nil).
      {
        intros k ys.
        revert k.
        induction ys as [|y ys IH]; intros k z; simpl.
        - rewrite Z.add_0_r. reflexivity.
        - rewrite IH.
          rewrite Zlength_cons.
          replace (k + Z.succ (Zlength ys)) with (k + 1 + Zlength ys) by lia.
          reflexivity.
      }
      unfold problem_62_prefix_z in *.
      replace (firstn (Z.to_nat (i - 1)) (tl input))
        with (sublist 1 i input) in PreH7.
      2: {
        destruct input as [|x xs].
        - destruct PreH5 as [H _]. contradiction.
        - unfold sublist. simpl.
          replace (Z.to_nat i) with (S (Z.to_nat (i - 1))) by lia.
          reflexivity.
      }
      replace (firstn (Z.to_nat i) (tl input))
        with (sublist 1 (i + 1) input).
      2: {
        destruct input as [|x xs].
        - destruct PreH5 as [H _]. contradiction.
        - unfold sublist. simpl.
          replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
          reflexivity.
      }
      rewrite PreH7.
      replace (i + 1 - 1) with i by lia.
      replace (firstn (Z.to_nat i) (tl input))
        with (sublist 1 (i + 1) input).
      2: {
        destruct input as [|x xs].
        - destruct PreH5 as [H _]. contradiction.
        - unfold sublist. simpl.
          replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
          reflexivity.
      }
      assert (Hsub :
        sublist 1 (i + 1) input =
        sublist 1 i input ++ Znth i input 0 :: nil).
      {
        rewrite (sublist_split 1 (i + 1) i input) by lia.
        rewrite (sublist_single 0 i input) by lia.
        reflexivity.
      }
      rewrite Hsub.
      rewrite Hderiv_snoc.
      assert (Hsub_len : Zlength (sublist 1 i input) = i - 1).
      {
        rewrite <- (Hderiv_len 1 (sublist 1 i input)).
        rewrite <- PreH7.
        exact PreH6.
      }
      rewrite Hsub_len.
      replace (1 + (i - 1)) with i by lia.
      reflexivity.
Qed.

Lemma proof_of_derivative_return_wit_1 : derivative_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = xs_size_pre) by lia.
  subst i.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 (xs_size_pre - 1) prefix).
  replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
  rewrite Z.sub_0_r.
  Exists prefix.
  split_pure_spatial.
  - cancel (IntArray.full out_pre (xs_size_pre - 1) prefix).
    cancel (IntArray.full xs_pre xs_size_pre input).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial.
      destruct PreH5 as [Hnonempty _].
      unfold problem_62_spec_z, derivative_62, problem_62_prefix_z in *.
      replace (firstn (Z.to_nat (xs_size_pre - 1)) (tl input))
        with (sublist 1 xs_size_pre input) in PreH7.
      2: {
        destruct input as [|x xs].
        - contradiction.
        - unfold sublist. simpl.
          replace (Z.to_nat xs_size_pre) with (S (Z.to_nat (xs_size_pre - 1))) by lia.
          reflexivity.
      }
      rewrite PreH7.
      destruct input as [|x xs].
      * contradiction.
      * simpl in *.
        rewrite Zlength_cons in PreH4.
        assert (Hlen_input : Zlength (x :: xs) = xs_size_pre).
        { rewrite Zlength_cons. exact PreH4. }
        unfold sublist.
        simpl.
        rewrite firstn_all2 by (rewrite Zlength_correct in Hlen_input; lia).
        reflexivity.
Qed.
