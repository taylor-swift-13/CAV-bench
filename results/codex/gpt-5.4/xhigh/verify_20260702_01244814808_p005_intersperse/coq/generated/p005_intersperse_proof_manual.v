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
From SimpleC.EE.CAV.verify_20260702_01244814808_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  Exists (Znth 0 l 0 :: nil).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
    cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.seg out_pre 0 (0 + 1) (Znth 0 l 0 :: nil)).
    replace (0 + 1) with 1 by lia.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      change 1 with (0 + 1).
      rewrite (sublist_single 0 0 l) by lia.
      simpl.
      reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers_pre numbers_size_pre l).
  Intros_p Hlen.
  assert (Hprefix_len : Zlength (sublist 0 i l) = i).
  {
    rewrite Zlength_sublist0.
    - lia.
    - split.
      + lia.
      + rewrite Hlen. lia.
  }
  assert (Hintersperse_snoc :
    intersperse_list (sublist 0 (i + 1) l) delimeter_pre =
    (intersperse_list (sublist 0 i l) delimeter_pre ++ delimeter_pre :: nil) ++
    Znth i l 0 :: nil).
  {
    assert (Hintersperse_snoc_nonempty :
      forall prefix,
        prefix <> nil ->
        forall x,
          intersperse_list (prefix ++ x :: nil) delimeter_pre =
          (intersperse_list prefix delimeter_pre ++ delimeter_pre :: nil) ++
          x :: nil).
    {
      induction prefix as [|a prefix' IH].
      - intros Hnil. contradiction.
      - destruct prefix' as [|b prefix''].
        + intros _. intros x. reflexivity.
        + intros _. intros x.
          change (intersperse_list ((a :: b :: prefix'') ++ x :: nil) delimeter_pre)
            with (a :: delimeter_pre :: intersperse_list ((b :: prefix'') ++ x :: nil) delimeter_pre).
          change ((intersperse_list (a :: b :: prefix'') delimeter_pre ++ delimeter_pre :: nil) ++ x :: nil)
            with (a :: delimeter_pre :: ((intersperse_list (b :: prefix'') delimeter_pre ++ delimeter_pre :: nil) ++ x :: nil)).
          rewrite (IH ltac:(discriminate) x).
          reflexivity.
    }
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    destruct (sublist 0 i l) as [|a prefix] eqn:Hprefix_eq.
    - rewrite Zlength_nil in Hprefix_len.
      lia.
    - apply Hintersperse_snoc_nonempty.
      discriminate.
  }
  Exists ((outl_2 ++ delimeter_pre :: nil) ++ Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg out_pre 0 (k + 1 + 1)
      ((outl_2 ++ delimeter_pre :: nil) ++ Znth i l 0 :: nil)).
    cancel (IntArray.undef_seg out_pre (k + 1 + 1) (2 * numbers_size_pre - 1)).
    cancel (IntArray.full numbers_pre numbers_size_pre l).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H5.
      rewrite <- Hintersperse_snoc.
      reflexivity.
    + dump_pre_spatial.
      rewrite !Zlength_app.
      rewrite H6.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists outl_2.
  assert (Hi : i = numbers_size_pre) by lia.
  subst i.
  subst k.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - sep_apply (IntArray.seg_to_full out_pre 0 (2 * numbers_size_pre - 1) outl_2).
    replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
    replace (2 * numbers_size_pre - 1 - 0) with (2 * numbers_size_pre - 1) by lia.
    cancel (IntArray.full numbers_pre numbers_size_pre l).
    cancel (IntArray.full out_pre (2 * numbers_size_pre - 1) outl_2).
  - dump_pre_spatial.
    exact H6.
Qed.
