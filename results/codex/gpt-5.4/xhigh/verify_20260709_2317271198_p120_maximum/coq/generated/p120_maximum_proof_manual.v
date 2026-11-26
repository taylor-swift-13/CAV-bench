Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260709_2317271198_p120_maximum Require Import p120_maximum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p120_maximum.
Local Open Scope sac.

Lemma proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Proof.
	pre_process.
	sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval arr_size_pre).
	change (sublist 0 0 input_l) with (@nil Z).
	rewrite (IntArray.seg_empty retval 0 0).
	split_pure_spatial.
	- cancel (IntArray.undef_seg retval 0 arr_size_pre).
	  cancel (IntArray.full arr_pre arr_size_pre input_l).
	- split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Proof.
	pre_process.
	prop_apply IntArray.full_Zlength.
	Intros_p Hlen.
	replace (sublist 0 (i + 1) input_l) with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
	2: {
		rewrite (sublist_split 0 (i + 1) i input_l) by lia.
		rewrite (sublist_single 0 i input_l) by lia.
		reflexivity.
	}
	split_pure_spatial.
	- cancel (IntArray.seg tmp 0 (i + 1) (sublist 0 i input_l ++ Znth i input_l 0 :: nil)).
	  cancel (IntArray.undef_seg tmp (i + 1) arr_size_pre).
	  cancel (IntArray.full arr_pre arr_size_pre input_l).
	- split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Proof.
	pre_process.
	assert (Hi : i = arr_size_pre) by lia.
	subst i.
	rewrite (sublist_self input_l arr_size_pre) by lia.
	split_pure_spatial.
	- cancel (IntArray.seg tmp 0 arr_size_pre input_l).
	  cancel (IntArray.undef_seg tmp arr_size_pre arr_size_pre).
	  cancel (IntArray.full arr_pre arr_size_pre input_l).
	- split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Proof.
	pre_process.
	Exists sorted_full_l_2.
	Exists sorted_l_2.
	sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval k_pre).
	unfold maximum_output_prefix.
	replace (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + 0) sorted_full_l_2) with (@nil Z).
	2: {
	  symmetry.
	  rewrite Z.add_0_r.
	  apply Zsublist_nil.
	  lia.
	}
	rewrite (IntArray.seg_empty retval 0 0).
	split_pure_spatial.
	- cancel (IntArray.undef_seg retval 0 k_pre).
	  cancel (IntArray.full tmp arr_size_pre sorted_full_l_2).
	  cancel (IntArray.full arr_pre arr_size_pre input_l).
	- split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Proof.
	pre_process.
	Exists sorted_full_l_2.
	Exists sorted_l_2.
	replace
	  (maximum_output_prefix sorted_full_l_2 arr_size_pre k_pre (i + 1))
	with
	  (maximum_output_prefix sorted_full_l_2 arr_size_pre k_pre i ++
	   Znth ((arr_size_pre - k_pre) + i) sorted_full_l_2 0 :: nil).
	2: {
		unfold maximum_output_prefix.
		replace (arr_size_pre - k_pre + (i + 1)) with ((arr_size_pre - k_pre + i) + 1) by lia.
		rewrite (sublist_split (arr_size_pre - k_pre) ((arr_size_pre - k_pre + i) + 1)
			(arr_size_pre - k_pre + i) sorted_full_l_2) by lia.
		rewrite (sublist_single 0 ((arr_size_pre - k_pre) + i) sorted_full_l_2) by lia.
		reflexivity.
	}
	split_pure_spatial.
	- cancel (IntArray.seg data 0 (i + 1)
		(maximum_output_prefix sorted_full_l_2 arr_size_pre k_pre i ++
		 Znth ((arr_size_pre - k_pre) + i) sorted_full_l_2 0 :: nil)).
	  cancel (IntArray.undef_seg data (i + 1) k_pre).
	  cancel (IntArray.full tmp arr_size_pre sorted_full_l_2).
	  cancel (IntArray.full arr_pre arr_size_pre input_l).
	- split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p120_maximum_return_wit_1 : p120_maximum_return_wit_1.
Proof.
	pre_process.
	assert (Hi : i = k_pre) by lia.
	subst i.
	Exists (maximum_output_prefix sorted_full_l arr_size_pre k_pre k_pre).
	Exists data_2.
	sep_apply (IntArray.seg_to_full data_2 0 k_pre
		(maximum_output_prefix sorted_full_l arr_size_pre k_pre k_pre)).
	replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
	rewrite Z.sub_0_r.
	split_pure_spatial.
	- cancel.
	- split_pures.
	  + dump_pre_spatial.
	    exact H.
	  + dump_pre_spatial.
	    exact H2.
	  + dump_pre_spatial.
	    unfold maximum_output_prefix.
	    rewrite Zlength_sublist by lia.
	    lia.
	  + dump_pre_spatial.
	    match goal with
	    | Hsub : sublist 0 arr_size_pre sorted_full_l = sorted_l |- _ =>
	        rewrite (sublist_self sorted_full_l arr_size_pre) in Hsub by lia;
	        subst sorted_l
	    end.
	    match goal with
	    | Hsorted0 : sorted_int_list_by 1 sorted_full_l |- _ =>
	        pose proof Hsorted0 as Hsorted_full;
	        unfold sorted_int_list_by in Hsorted_full;
	        cbn [Z.eqb] in Hsorted_full
	    end.
	    match goal with
	    | Hperm0 : Permutation input_l sorted_full_l |- _ =>
	        pose proof Hperm0 as Hperm_full
	    end.
	    set (output_l := maximum_output_prefix sorted_full_l arr_size_pre k_pre k_pre).
	    set (rest_of_arr := sublist 0 (arr_size_pre - k_pre) sorted_full_l).
	    assert (Hconcat : sorted_full_l = rest_of_arr ++ output_l).
	    {
	      unfold rest_of_arr, output_l, maximum_output_prefix.
	      replace (arr_size_pre - k_pre + k_pre) with arr_size_pre by lia.
	      rewrite <- (sublist_self sorted_full_l arr_size_pre) at 1 by lia.
	      rewrite (sublist_split 0 arr_size_pre (arr_size_pre - k_pre) sorted_full_l) by lia.
	      reflexivity.
	    }
	    unfold rest_of_arr, output_l in Hconcat.
	    assert (Hsuffix_sorted :
	      forall prefix suffix,
	        Sorted Z.le (prefix ++ suffix) ->
	        Sorted Z.le suffix).
	    {
	      induction prefix as [|a prefix IH]; intros suffix Hsorted.
	      - exact Hsorted.
	      - simpl in Hsorted.
	        apply IH.
	        apply (proj1 (Sorted_inv Hsorted)).
	    }
	    assert (Hcross :
	      forall prefix suffix x y,
	        Sorted Z.le (prefix ++ suffix) ->
	        In x suffix ->
	        In y prefix ->
	        y <= x).
	    {
	      induction prefix as [|a prefix IH]; intros suffix x y Hsorted Hinx Hiny.
	      - inversion Hiny.
	      - simpl in Hsorted.
	        simpl in Hiny.
	        destruct Hiny as [<- | Hiny].
	        + pose proof (@Sorted_extends Z Z.le Z.le_trans a (prefix ++ suffix) Hsorted) as Hall.
	          apply Forall_forall with (x := x) in Hall.
	          2: { apply in_or_app. right. exact Hinx. }
	          exact Hall.
	        + apply Sorted_inv in Hsorted as [Htail _].
	          apply IH with (suffix := suffix); auto.
	    }
	    unfold problem_120_spec.
	    split.
	    * unfold output_l, maximum_output_prefix.
	      rewrite Zlength_sublist by lia.
	      lia.
	    * split.
	      { unfold output_l.
	        apply Hsuffix_sorted with
	          (prefix := sublist 0 (arr_size_pre - k_pre) sorted_full_l).
	        rewrite <- Hconcat.
	        exact Hsorted_full.
	      }
	      { exists rest_of_arr.
	        split.
	        - eapply Permutation_trans.
	          2: apply Permutation_sym; exact Hperm_full.
	          rewrite Hconcat.
	          apply Permutation_app_comm.
	        - intros x y Hinx Hiny.
	          unfold rest_of_arr in Hiny.
	          unfold output_l in Hinx.
	          apply (Hcross
	            (sublist 0 (arr_size_pre - k_pre) sorted_full_l)
	            (maximum_output_prefix sorted_full_l arr_size_pre k_pre k_pre)
	            x y).
	          + rewrite <- Hconcat.
	            exact Hsorted_full.
	          + exact Hinx.
	          + exact Hiny.
	      }
Qed.

Lemma proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Proof.
	pre_process.
	assert (Hk : k_pre = 0) by lia.
	subst k_pre.
	Exists (@nil Z).
	Exists retval_2.
	rewrite IntArray.undef_full_empty.
	rewrite (IntArray.full_empty retval_2 0).
	split_pure_spatial.
	- cancel (IntArray.full arr_pre arr_size_pre input_l).
	  cancel.
	- split_pures.
	  + dump_pre_spatial.
	    exact H0.
	  + dump_pre_spatial.
	    exact H.
	  + dump_pre_spatial.
	    rewrite Zlength_nil.
	    lia.
	  + dump_pre_spatial.
	    unfold problem_120_spec.
	    split.
	    * rewrite Zlength_nil.
	      lia.
	    * split.
	      { constructor. }
	      { exists input_l.
	        split.
	        - rewrite app_nil_l.
	          apply Permutation_refl.
	        - intros x y Hinx.
	          inversion Hinx.
	      }
	  + dump_pre_spatial.
	    lia.
Qed.
