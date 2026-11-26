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
From SimpleC.EE.CAV.verify_20260715_2236187319_p062_derivative Require Import p062_derivative_goal.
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
  destruct PreH5 as [_ Hsafe].
  pose proof (Hsafe i) as Hrange.
  assert (1 <= i < Zlength input) by lia.
  specialize (Hrange H).
  entailer!.
Qed.

Lemma proof_of_derivative_entail_wit_1 : derivative_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre (xs_size_pre - 1)).
  replace (1 - 1) with 0 by lia.
  Exists (@nil Z).
  rewrite (IntArray.seg_empty out_pre 0 0).
  unfold problem_62_prefix_z.
  simpl.
  entailer!.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  pre_process.
  Exists (app prefix_2 (cons (i * Znth i input 0) nil)).
  split_pure_spatial.
  - replace ((i - 1) + 1) with i by lia.
    replace ((i + 1) - 1) with i by lia.
    cancel (IntArray.seg out_pre 0 i (app prefix_2 (cons (i * Znth i input 0) nil))).
    cancel (IntArray.undef_seg out_pre i (xs_size_pre - 1)).
    cancel (IntArray.full xs_pre xs_size_pre input).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact PreH4.
    + dump_pre_spatial; exact PreH5.
    + dump_pre_spatial.
      assert (Hderiv_app_single :
        forall (k : Z) (l : list Z) (z : Z),
          derivative_from_62 k (l ++ z :: nil) =
          derivative_from_62 k l ++ (k + Z.of_nat (length l)) * z :: nil).
      {
        intros k l. revert k.
        induction l as [|a l IH]; intros k z; simpl.
        - replace (k + 0) with k by lia. reflexivity.
        - rewrite (IH (k + 1) z).
          replace (k + Z.pos (Pos.of_succ_nat (Datatypes.length l)))
            with (k + 1 + Z.of_nat (Datatypes.length l)) by lia.
          reflexivity.
      }
      destruct PreH5 as [Hnonempty _].
      destruct input as [|x xs].
      { contradiction. }
      simpl in *.
      rewrite Zlength_cons in PreH4 by lia.
      assert (Hxs_len : Zlength xs = xs_size_pre - 1) by lia.
      set (j := i - 1).
      assert (Hj : i = j + 1) by (unfold j; lia).
      rewrite PreH6.
      unfold problem_62_prefix_z.
      simpl.
      replace ((i + 1) - 1) with i by lia.
      rewrite Hj.
      change (firstn (Z.to_nat (j + 1)) xs) with (sublist 0 (j + 1) xs).
      change (firstn (Z.to_nat j) xs) with (sublist 0 j xs).
      replace (sublist 0 (j + 1) xs) with (sublist 0 j xs ++ Znth j xs 0 :: nil).
      2: {
        assert (Hj_range : 0 <= j < Zlength xs) by (unfold j; lia).
        rewrite (sublist_split 0 (j + 1) j xs) by lia.
        rewrite (sublist_single 0 j xs) by exact Hj_range.
        reflexivity.
      }
      rewrite Hderiv_app_single.
      rewrite Znth_cons by (unfold j; lia).
      replace (1 + Z.of_nat (length (sublist 0 j xs))) with (j + 1).
      2: {
        rewrite sublist_length by (unfold j; lia).
        lia.
      }
      replace (j + 1 - 1) with j by lia.
      change (firstn (Z.to_nat j) xs) with (sublist 0 j xs).
      reflexivity.
Qed.

Lemma proof_of_derivative_return_wit_1 : derivative_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = xs_size_pre) by lia.
  subst i.
  Exists prefix.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full out_pre 0 (xs_size_pre - 1) prefix).
    replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
    rewrite Z.sub_0_r.
    cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.full out_pre (xs_size_pre - 1) prefix).
  - split_pures.
    + dump_pre_spatial. unfold problem_62_spec_z, derivative_62.
      destruct PreH5 as [Hnonempty _].
      destruct input as [|x xs].
      { contradiction. }
      simpl in *.
      reflexivity.
    + dump_pre_spatial.
      destruct PreH5 as [Hnonempty _].
      destruct input as [|x xs].
      { contradiction. }
      simpl in *.
      rewrite Zlength_cons in PreH4 by lia.
      unfold problem_62_prefix_z in PreH6.
      rewrite PreH6.
      rewrite Zlength_correct.
      assert (Hlen_deriv_nat :
        forall (k : Z) (l : list Z),
          length (derivative_from_62 k l) = length l).
      {
        intros k l. revert k.
        induction l as [|a l IH]; intros k; simpl.
        - reflexivity.
        - rewrite (IH (k + 1)). reflexivity.
      }
      rewrite Hlen_deriv_nat.
      rewrite Zlength_correct in PreH4.
      replace (Z.to_nat (xs_size_pre - 1)) with (length xs) by lia.
      rewrite firstn_all2.
      2: apply le_n.
      replace (xs_size_pre - 1) with (Z.of_nat (length xs)) by lia.
      reflexivity.
Qed.
