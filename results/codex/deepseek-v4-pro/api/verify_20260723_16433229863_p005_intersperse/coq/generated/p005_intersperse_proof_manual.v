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
From SimpleC.EE.CAV.verify_20260723_16433229863_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Import ListNotations.
Local Open Scope sac.

Lemma intersperse_list_snoc : forall (xs : list Z) (x d : Z),
    xs <> nil ->
    intersperse_list (xs ++ [x]) d = intersperse_list xs d ++ [d; x].
Proof.
  induction xs as [|a xs]; intros x d Hxs.
  - exfalso; apply Hxs; reflexivity.
  - destruct xs as [|b xs].
    + simpl. reflexivity.
    + simpl.
      simpl in IHxs.
      rewrite IHxs.
      * reflexivity.
      * intro Hnil. inversion Hnil.
Qed.

Lemma proof_of_p005_intersperse_safety_wit_8 : p005_intersperse_safety_wit_8.
Proof.
  pre_process.
  sep_apply IntArray.full_length_range.
  Intros_p Hbound.
  entailer!.
  destruct Hbound as [Hbound_l Hbound_r].
  assert (sizeof (INT) = 4) by (compute; reflexivity).
  lia.
Qed.

Lemma proof_of_p005_intersperse_safety_wit_10 : p005_intersperse_safety_wit_10.
Proof.
  pre_process.
  sep_apply IntArray.full_length_range.
  Intros_p Hbound.
  entailer!.
  destruct Hbound as [Hbound_l Hbound_r].
  assert (sizeof (INT) = 4) by (compute; reflexivity).
  lia.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  Exists [Znth 0 l 0].
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  sep_apply (IntArray.full_split_to_missing_i numbers_pre 0 numbers_size_pre l).
  sep_apply (IntArray.missing_i_to_full (numbers_pre + 0 * sizeof (INT)) (Znth 0 l 0)).
  replace (numbers_pre + 0 * sizeof (INT)) with numbers_pre by lia.
  sep_apply (IntArray.undef_full_to_undef_seg out_pre (2 * numbers_size_pre - 1)).
  sep_apply (IntArray.missing_i_merge_to_full numbers_pre 0 0 numbers_size_pre l (Znth 0 l 0)).
  2: { reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre l).
    sep_apply (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
    cancel (IntArray.undef_seg out_pre 1 (2 * numbers_size_pre - 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      replace (sublist 0 1 l) with [Znth 0 l 0].
      2: {
        rewrite (sublist_single 0 0 l) by lia.
        reflexivity.
      }
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  Exists (out_prefix_2 ++ [delimeter_pre; Znth i l 0]).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 ((k + 1) + 1) (out_prefix_2 ++ [delimeter_pre; Znth i l 0])).
    cancel (IntArray.undef_seg out_pre ((k + 1) + 1) (2 * numbers_size_pre - 1)).
    cancel (IntArray.full numbers_pre numbers_size_pre l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite H6.
      lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite H7.
      simpl.
      rewrite Zlength_cons, Zlength_nil.
      lia.
    + dump_pre_spatial.
      rewrite H.
      assert (Hne : sublist 0 i l <> nil).
      {
        intro Hnil.
        apply Zlength_nil_inv in Hnil.
        rewrite Zlength_sublist' in Hnil.
        pose proof (Zlength_nonneg l).
        assert (i > 0) by lia.
        lia.
      }
      rewrite (intersperse_list_snoc (sublist 0 i l) (Znth i l 0) delimeter_pre Hne).
      rewrite H.
      replace (sublist 0 i l ++ [Znth i l 0]) with (sublist 0 (i + 1) l).
      2: {
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        reflexivity.
      }
      reflexivity.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  rewrite IntArray.undef_seg_empty.
  replace (2 * numbers_size_pre - 1 - 0) with (2 * numbers_size_pre - 1) by lia.
  sep_apply (IntArray.seg_to_full out_pre 0 (2 * numbers_size_pre - 1) out_prefix).
  replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full out_pre (2 * numbers_size_pre - 1) out_prefix).
    cancel (IntArray.full numbers_pre numbers_size_pre l).
  - dump_pre_spatial.
    rewrite H.
    rewrite sublist_same by lia.
    reflexivity.
Qed.
