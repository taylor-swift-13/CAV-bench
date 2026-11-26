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
From SimpleC.EE.CAV.verify_20260609_17312620935_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
	intros x_pre.
	repeat (split_pure_spatial || split_pures).
	- Intros_p Hge.
		Intros_p Hmin.
		Intros_p Hmax.
		cancel.
	-
		Intros_p Hge.
		Intros_p Hmin.
		Intros_p Hmax.
		dump_pre_spatial.
		change (x_pre = Z.abs x_pre).
		symmetry.
		apply Z.abs_eq.
		lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
	intros x_pre.
	repeat (split_pure_spatial || split_pures).
	- Intros_p Hlt.
		Intros_p Hmin.
		Intros_p Hmax.
		cancel.
	-
		Intros_p Hlt.
		Intros_p Hmin.
		Intros_p Hmax.
		dump_pre_spatial.
		change (- x_pre = Z.abs x_pre).
		symmetry.
		apply Z.abs_neq.
		lia.
Qed.

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
	pre_process.
	split_pures.
	- dump_pre_spatial.
	  unfold digit_scan_state in H14.
	  destruct H14 as [_ [fuel [Hcur [Hlt [Hsum [Hsumcur Heq]]]]]].
	  assert (Hwmod : 0 <= w % 10 < 10) by (exact (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia))).
	  assert (Hwle : w % 10 <= w) by lia.
	  lia.
	- dump_pre_spatial.
	  unfold digit_scan_state in H14.
	  destruct H14 as [_ [fuel [Hcur [Hlt [Hsum [Hsumcur Heq]]]]]].
	  assert (Hwmod : 0 <= w % 10 < 10) by (exact (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia))).
	  lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
	pre_process.
	split_pure_spatial.
	- cancel.
	- split_pures.
	  + dump_pre_spatial. exact H.
	  + dump_pre_spatial. exact H0.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H3.
	  + dump_pre_spatial.
	    unfold count_nums_prefix, count_nums_impl.
	    simpl.
	    split; [lia|reflexivity].
Qed.

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
	pre_process.
	split_pure_spatial.
	- cancel.
	- dump_pre_spatial.
	  unfold problem_108_spec.
	  unfold count_nums_prefix in H9.
	  assert (Hi : i = n_size_pre) by lia.
	  subst i.
	  rewrite (sublist_self input_l n_size_pre) in H9 by exact H6.
	  destruct H9 as [_ H9].
	  exact H9.
Qed.

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
	pre_process.
	split_pures.
	- dump_pre_spatial.
	  unfold count_nums_int_range in H9.
	  assert (Hi : 0 <= i < Zlength input_l) by lia.
	  specialize (H9 i Hi).
	  lia.
	- dump_pre_spatial.
		unfold count_nums_int_range in H9.
		assert (Hi : 0 <= i < Zlength input_l) by lia.
		specialize (H9 i Hi).
		lia.
Qed.

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
	pre_process.
	split_pure_spatial.
	- cancel.
	- split_pures.
	  + dump_pre_spatial. exact H2.
	  + dump_pre_spatial. exact H3.
	  + dump_pre_spatial. exact H4.
	  + dump_pre_spatial. exact H1.
	  + dump_pre_spatial. exact H6.
	  + dump_pre_spatial. exact H7.
	  + dump_pre_spatial. exact H8.
	  + dump_pre_spatial. exact H10.
	  + dump_pre_spatial. exact H11.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial. lia.
	  + dump_pre_spatial.
	    rewrite H.
	    apply Z.abs_nonneg.
	  + dump_pre_spatial.
	    rewrite H.
	    assert (Hi : 0 <= i < Zlength input_l) by lia.
	    unfold count_nums_int_range in H10.
	    specialize (H10 i Hi).
	    apply Z.abs_le.
	    lia.
	  + dump_pre_spatial.
	    unfold digit_scan_state.
	    split.
	    * assert (Hi : 0 <= i < Zlength input_l) by lia.
	      unfold count_nums_int_range in H10.
	      specialize (H10 i Hi).
	      split; [apply Z.abs_nonneg|].
	      apply Z.abs_le.
	      lia.
	    * exists 11%nat.
	      split.
	      { rewrite H. split; [lia|reflexivity]. }
	      split.
	      { rewrite H.
	        assert (Hi : 0 <= i < Zlength input_l) by lia.
	        unfold count_nums_int_range in H10.
	        specialize (H10 i Hi).
	        assert (Habs : Zabs (Znth i input_l 0) <= 2147483647) by (apply Z.abs_le; lia).
	        assert (Hpow : (2147483647 < 10 ^ Z.of_nat 11)%Z).
	        { vm_compute. reflexivity. }
	        lia. }
	      split; [lia|].
	      split.
	      { rewrite H.
	        assert (Hi : 0 <= i < Zlength input_l) by lia.
	        unfold count_nums_int_range in H10.
	        specialize (H10 i Hi).
	        assert (Habs : Zabs (Znth i input_l 0) <= 2147483647) by (apply Z.abs_le; lia).
	        exact Habs. }
	      rewrite H. reflexivity.
Qed.
