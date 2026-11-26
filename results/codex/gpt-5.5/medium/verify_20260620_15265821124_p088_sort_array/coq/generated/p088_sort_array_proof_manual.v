Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_15265821124_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260620_15265821124_p088_sort_array.deps Require Import p088_sort_array.
Local Open Scope sac.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  destruct H6 as [Hrange Hsum].
  pose proof (Hrange 0 ltac:(lia)) as Hfirst.
  pose proof (Hrange (array_size_pre - 1) ltac:(lia)) as Hlast.
  split_pures.
  - dump_pre_spatial.
    rewrite <- H5 in Hsum.
    apply Hsum.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process.
  subst array_size_pre.
  assert (input_l = nil) as Hnil.
  { apply Zlength_nil_inv. lia. }
  subst input_l.
  rewrite IntArray.undef_full_empty.
  rewrite !IntArray.full_empty.
  split_pure_spatial.
  - Intros_p Hzero.
    cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; reflexivity).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; cbv [problem_88_spec]; simpl; split; [constructor | reflexivity]).
Qed.

Lemma proof_of_p088_sort_array_entail_wit_2 : p088_sort_array_entail_wit_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 array_size_pre).
  change (copy_prefix 0 input_l) with (@nil Z).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel ((&(retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&(retval # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 array_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
Qed.

Lemma proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Proof.
  pre_process.
  Exists (copied_l_2 ++ [Znth i input_l 0]).
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.seg data 0 (i + 1) (copied_l_2 ++ [Znth i input_l 0])).
    cancel (IntArray.undef_seg data (i + 1) array_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold copy_prefix.
      unfold copy_prefix in H10.
      rewrite H10.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      reflexivity.
    + rewrite H11.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      reflexivity.
    + rewrite Zlength_app.
      rewrite Zlength_cons, Zlength_nil.
      lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre) by lia.
  subst i.
  assert (Hcopied : copied_l = input_l).
  {
    rewrite H11.
    rewrite Hi.
    rewrite (sublist_self input_l array_size_pre) by lia.
    reflexivity.
  }
  subst copied_l.
  rewrite <- H7.
  rewrite IntArray.undef_seg_empty.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 array_size_pre input_l).
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    replace (data + 0 * sizeof (INT)) with data by lia.
    replace (array_size_pre - 0) with array_size_pre by lia.
    cancel (IntArray.full data array_size_pre input_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_6 : p088_sort_array_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_l_2.
  Exists sorted_l_2.
  change (reverse_loop array_size_pre 0 sorted_l_2) with sorted_l_2.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "t" )) t).
    cancel (((( &( "t" ) )) # Int |->_)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data array_size_pre sorted_l_2).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; rewrite zdiv_equiv; lia).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
    all: try (dump_pre_spatial; apply H11; assumption).
    all: dump_pre_spatial.
    + rewrite (zdiv_equiv array_size_pre 2) by lia.
      apply Z.div_pos; lia.
    + pose proof (Permutation_length H9) as Hperm.
      apply f_equal with (f := Z.of_nat) in Hperm.
      repeat rewrite <- Zlength_correct in Hperm.
      lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_7 : p088_sort_array_entail_wit_7.
Proof.
  pre_process.
  Exists sorted_l_2.
  Exists (replace_Znth (array_size_pre - 1 - i) (Znth i rev_l_2 0)
    (replace_Znth i (Znth (array_size_pre - 1 - i) rev_l_2 0) rev_l_2)).
  assert (Hrev_step :
    replace_Znth (array_size_pre - 1 - i) (Znth i rev_l_2 0)
      (replace_Znth i (Znth (array_size_pre - 1 - i) rev_l_2 0) rev_l_2) =
    reverse_loop array_size_pre (i + 1) sorted_l_2).
  {
    unfold reverse_loop.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    fold (reverse_loop array_size_pre i sorted_l_2).
    rewrite <- H10.
    unfold reverse_step.
    reflexivity.
  }
  assert (Hdiv_upper : array_size_pre ÷ 2 < array_size_pre).
  {
    rewrite (zdiv_equiv array_size_pre 2) by lia.
    apply Z.div_lt_upper_bound; lia.
  }
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "t" )) (Znth i rev_l_2 0)).
    cancel (((( &( "t" ) )) # Int |->_)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data array_size_pre
      (replace_Znth (array_size_pre - 1 - i) (Znth i rev_l_2 0)
        (replace_Znth i (Znth (array_size_pre - 1 - i) rev_l_2 0) rev_l_2))).
  - split_pures.
    all: try (dump_pre_spatial; rewrite !Zlength_replace_Znth; assumption).
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_p088_sort_array_entail_wit_8 : p088_sort_array_entail_wit_8.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre ÷ 2) by lia.
  subst i.
  Exists sorted_l_2.
  rewrite H10.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "i" )) (array_size_pre ÷ 2)).
    cancel (((( &( "i" ) )) # Int |->_)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data array_size_pre
      (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l_2)).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; subst input_l; rewrite Zlength_nil; lia).
    all: try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_p088_sort_array_entail_wit_9_2 : p088_sort_array_entail_wit_9_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "i" )) i).
    sep_apply_l_atomic (store_int_undef_store_int (&( "t" )) t).
    cancel (((( &( "i" ) )) # Int |->_)).
    cancel (((( &( "t" ) )) # Int |->_)).
    cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data array_size_pre sorted_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    apply H10; assumption.
Qed.

Lemma proof_of_p088_sort_array_return_wit_1 : p088_sort_array_return_wit_1.
Proof.
  pre_process.
  assert (Houtlen : array_size_pre = Zlength output_l_2).
  {
    match goal with
    | Hlen : array_size_pre = Zlength input_l,
      Hspec : problem_88_spec input_l output_l_2 |- _ =>
        destruct Hspec as [Hperm _];
        pose proof (Permutation_length Hperm) as Hplen;
        apply f_equal with (f := Z.of_nat) in Hplen;
        repeat rewrite <- Zlength_correct in Hplen;
        lia
    end.
  }
  Exists output_l_2 data_2.
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data_2 array_size_pre output_l_2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof.
  pre_process.
  Exists input_l data_2.
  split_pure_spatial.
  - cancel ((&(out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&(out # "<anonymous struct>" ->ₛ "size")) # Int |-> array_size_pre).
    cancel (IntArray.full array_pre array_size_pre input_l).
    cancel (IntArray.full data_2 array_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; subst input_l; rewrite Zlength_nil; lia.
    + dump_pre_spatial; assumption.
Qed.
