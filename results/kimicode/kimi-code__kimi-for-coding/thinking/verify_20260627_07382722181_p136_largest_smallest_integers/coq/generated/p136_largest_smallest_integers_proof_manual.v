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
From SimpleC.EE.CAV.verify_20260627_07382722181_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
From SimpleC.EE.CAV.verify_20260627_07382722181_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_lib.
Local Open Scope sac.

Ltac destruct_largest_smallest_prefix :=
  match goal with
  | H : largest_smallest_prefix _ _ _ _ |- _ =>
    destruct H as [Hrange [Hneg Hpos]]
  end.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state, sublist.
      split; [lia |].
      split.
      * left. split; [reflexivity |].
        intros x Hx. contradiction Hx.
      * left. split; [reflexivity |].
        intros x Hx. contradiction Hx.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      subst minpos.
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        apply largest_negative_state_app_nonneg; [exact Hneg | lia].
      * rewrite sublist_0_Si_app by lia.
        apply smallest_positive_state_app_first_pos; [exact Hpos | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      assert (Hminpos : minpos > 0) by (apply (smallest_positive_state_nonzero_pos _ _ Hpos); exact H0).
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        apply largest_negative_state_app_nonneg; [exact Hneg | lia].
      * rewrite sublist_0_Si_app by lia.
        eapply smallest_positive_state_app_update_pos; [exact Hpos | lia | lia | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      subst maxneg.
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        apply largest_negative_state_app_first_neg; [exact Hneg | lia].
      * rewrite sublist_0_Si_app by lia.
        apply smallest_positive_state_app_nonpos; [exact Hpos | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      assert (Hmaxneg : maxneg < 0) by (apply (largest_negative_state_nonzero_neg _ _ Hneg); exact H1).
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        eapply largest_negative_state_app_update_neg; [exact Hneg | lia | lia | lia].
      * rewrite sublist_0_Si_app by lia.
        apply smallest_positive_state_app_nonpos; [exact Hpos | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        apply largest_negative_state_app_nonneg; [exact Hneg | lia].
      * rewrite sublist_0_Si_app by lia.
        apply smallest_positive_state_app_nonpos; [exact Hpos | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      assert (Hmaxneg : maxneg < 0) by (apply (largest_negative_state_nonzero_neg _ _ Hneg); exact H1).
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        eapply largest_negative_state_app_keep_neg; [exact Hneg | lia | lia | lia].
      * rewrite sublist_0_Si_app by lia.
        apply smallest_positive_state_app_nonpos; [exact Hpos | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold largest_smallest_prefix in *.
      assert (Hminpos : minpos > 0) by (apply (smallest_positive_state_nonzero_pos _ _ Hpos); exact H0).
      split; [lia |].
      split.
      * rewrite sublist_0_Si_app by lia.
        apply largest_negative_state_app_nonneg; [exact Hneg | lia].
      * rewrite sublist_0_Si_app by lia.
        eapply smallest_positive_state_app_keep_pos; [exact Hpos | lia | lia | lia].
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Exists (maxneg :: minpos :: nil) 2 retval_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    sep_apply_l_atomic (IntArray_store_two_to_full retval_2 maxneg minpos).
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      destruct_largest_smallest_prefix.
      unfold problem_136_spec, largest_smallest_prefix in *.
      assert (Hi : i = Zlength input_l) by lia.
      rewrite Hi in Hneg, Hpos.
      rewrite (sublist_self input_l (Zlength input_l) eq_refl) in *.
      exists maxneg, minpos.
      split; [reflexivity |].
      split.
      * split; [lia |]. split; [exact Hneg | exact Hpos].
      * split; [apply largest_negative_state_to_is_largest_negative; exact Hneg |
                 apply smallest_positive_state_to_is_smallest_positive; exact Hpos].
Qed.
