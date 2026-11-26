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
From SimpleC.EE.CAV.verify_20260703_0223551225_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
From SimpleC.EE.CAV.verify_20260703_0223551225_p026_remove_duplicates Require Import p026_remove_duplicates_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p026_remove_duplicates.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  change (sublist 0 0 l) with (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_not_contains, list_contains.
      simpl.
      tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace (i - 0) with i in * by lia.
      match goal with
      | Hprefix : list_not_contains x_pre (sublist 0 i l),
        Hneq : Znth i l 0 <> x_pre |- list_not_contains x_pre (sublist 0 (i + 1) l) =>
          unfold list_not_contains, list_contains in *;
          intro Hin;
          rewrite (sublist_split 0 (i + 1) i l) in Hin by lia;
          rewrite (sublist_single 0 i l) in Hin by lia;
          simpl in Hin;
          apply in_app_or in Hin as [Hin | Hin];
          [exact (Hprefix Hin) | destruct Hin as [Hin | Hin]; [subst; contradiction | contradiction]]
      | Hprefix : list_not_contains x_pre (sublist 0 i l),
        Hneq : x_pre <> Znth i l 0 |- list_not_contains x_pre (sublist 0 (i + 1) l) =>
          unfold list_not_contains, list_contains in *;
          intro Hin;
          rewrite (sublist_split 0 (i + 1) i l) in Hin by lia;
          rewrite (sublist_single 0 i l) in Hin by lia;
          simpl in Hin;
          apply in_app_or in Hin as [Hin | Hin];
          [exact (Hprefix Hin) | destruct Hin as [Hin | Hin]; [subst; contradiction | contradiction]]
      end.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi : i = n_pre) by lia.
      subst i.
      assert (Hlen : Zlength l = n_pre) by lia.
      match goal with
      | Hnot : list_not_contains x_pre (sublist 0 n_pre l) |- list_not_contains x_pre l =>
          unfold list_not_contains in *;
          rewrite (sublist_self l n_pre) in Hnot by exact (eq_sym Hlen);
          exact Hnot
      end.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace (i - 0) with i in * by lia.
      unfold list_contains.
      unfold Znth in *.
      assert (Hin : In (nth (Z.to_nat i) l 0) l).
      { pose proof (Zlength_correct l) as Hlen. apply nth_In. lia. }
      match goal with
      | Heq : nth (Z.to_nat i) l 0 = x_pre |- In x_pre l =>
          rewrite <- Heq; exact Hin
      | Heq : x_pre = nth (Z.to_nat i) l 0 |- In x_pre l =>
          rewrite Heq; exact Hin
      end.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_3 0 0).
  rewrite (IntArray.seg_empty retval_4 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 numbers_size_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_4 0 numbers_size_pre).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop, seen_values, seen_values_aux, duplicate_values.
      simpl.
      split; [lia | split; reflexivity].
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_1 : p026_remove_duplicates_entail_wit_6_1.
Proof.
  pre_process.
  Exists (has2_l_2 ++ ((Znth i input_l 0) :: nil)%list).
  Exists has1_l_2.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
      unfold list_contains, list_not_contains in *.
      unfold remove_duplicates_first_loop in H22 |- *.
      destruct H22 as [Hrange [Hseen_eq Hdup_eq]].
      assert (Hsubl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ ((Znth i input_l 0) :: nil)%list).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      split; [lia |].
      split.
      * rewrite Hseen_eq.
        rewrite Hsubl.
        symmetry.
        apply seen_values_snoc_in.
        rewrite Hseen_eq in H0.
        exact H0.
      * rewrite Hdup_eq.
        rewrite Hsubl.
        symmetry.
        apply duplicate_values_snoc_seen_not_dup with (seen := (@nil Z)) (dups := (@nil Z)).
        { intros v Hv. contradiction. }
        { rewrite Hseen_eq in H0. exact H0. }
        { rewrite Hdup_eq in H3. exact H3. }
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_2 : p026_remove_duplicates_entail_wit_6_2.
Proof.
  pre_process.
  Exists has2_l_2.
  Exists (has1_l_2 ++ ((Znth i input_l 0) :: nil)%list).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
      unfold list_contains, list_not_contains in *.
      unfold remove_duplicates_first_loop in H22 |- *.
      destruct H22 as [Hrange [Hseen_eq Hdup_eq]].
      assert (Hsubl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ ((Znth i input_l 0) :: nil)%list).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      split; [lia |].
      split.
      * rewrite Hseen_eq.
        rewrite Hsubl.
        symmetry.
        apply seen_values_snoc_notin.
        rewrite Hseen_eq in H0.
        exact H0.
      * rewrite Hdup_eq.
        rewrite Hsubl.
        symmetry.
        apply duplicate_values_snoc_not_seen_not_dup with (seen := (@nil Z)) (dups := (@nil Z)).
        { intros v Hv. contradiction. }
        { rewrite Hseen_eq in H0. exact H0. }
        { rewrite Hdup_eq in H3. exact H3. }
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_6_3 : p026_remove_duplicates_entail_wit_6_3.
Proof.
  pre_process.
  Exists has2_l_2.
  Exists has1_l_2.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; reflexivity).
    + dump_pre_spatial.
      unfold list_contains in H0.
      unfold remove_duplicates_first_loop in H19 |- *.
      destruct H19 as [Hrange [Hseen_eq Hdup_eq]].
      assert (Hsubl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ ((Znth i input_l 0) :: nil)%list).
      {
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        reflexivity.
      }
      split; [lia |].
      split.
      * rewrite Hseen_eq.
        rewrite Hsubl.
        symmetry.
        apply seen_values_snoc_in.
        rewrite Hdup_eq in H0.
        exact (duplicate_values_in_seen _ _ H0).
      * rewrite Hdup_eq.
        rewrite Hsubl.
        symmetry.
        apply duplicate_values_snoc_dup.
        rewrite Hdup_eq in H0.
        exact H0.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_7 : p026_remove_duplicates_entail_wit_7.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists has2_l_2.
  Exists has1_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data numbers_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - repeat cancel.
	  - split_pures.
	    all: try (dump_pre_spatial; assumption).
	    all: try (dump_pre_spatial; lia).
	    all: try (dump_pre_spatial; reflexivity).
	    + dump_pre_spatial.
	      assert (Hi : i = numbers_size_pre) by lia.
	      subst i.
	      exact H16.
	    + dump_pre_spatial.
	      unfold remove_duplicates_second_loop.
	      simpl.
	      repeat split; try lia; reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_1 : p026_remove_duplicates_entail_wit_8_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ ((Znth i input_l 0) :: nil)%list).
  Exists has2_l_2.
  Exists has1_l_2.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  split_pure_spatial.
  - repeat cancel.
	  - split_pures.
	    all: try (dump_pre_spatial; assumption).
	    all: try (dump_pre_spatial; lia).
	    all: try (dump_pre_spatial; reflexivity).
	    + dump_pre_spatial.
	      unfold list_not_contains in H1.
	      unfold remove_duplicates_second_loop in H24 |- *.
	      destruct H24 as [Hrange Hout_eq].
	      assert (Hsubl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ ((Znth i input_l 0) :: nil)%list).
	      {
	        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
	        rewrite (sublist_single 0 i input_l) by lia.
	        reflexivity.
	      }
	      split; [lia |].
	      rewrite Hout_eq.
	      rewrite Hsubl.
	      symmetry.
	      rewrite filter_not_in_app.
	      simpl.
	      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin | Hnotin].
	      * contradiction.
	      * reflexivity.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_8_2 : p026_remove_duplicates_entail_wit_8_2.
Proof.
  pre_process.
  Exists output_l_2.
  Exists has2_l_2.
  Exists has1_l_2.
  split_pure_spatial.
  - repeat cancel.
	  - split_pures.
	    all: try (dump_pre_spatial; assumption).
	    all: try (dump_pre_spatial; lia).
	    all: try (dump_pre_spatial; reflexivity).
	    + dump_pre_spatial.
	      unfold list_contains in H1.
	      unfold remove_duplicates_second_loop in H24 |- *.
	      destruct H24 as [Hrange Hout_eq].
	      assert (Hsubl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ ((Znth i input_l 0) :: nil)%list).
	      {
	        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
	        rewrite (sublist_single 0 i input_l) by lia.
	        reflexivity.
	      }
	      split; [lia |].
	      rewrite Hout_eq.
	      rewrite Hsubl.
	      symmetry.
	      rewrite filter_not_in_app.
	      simpl.
	      destruct (in_dec Z.eq_dec (Znth i input_l 0) has2_l_2) as [Hin | Hnotin].
	      * rewrite app_nil_r. reflexivity.
	      * contradiction.
Qed.
