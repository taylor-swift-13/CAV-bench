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
Require Import Logic.LogicGenerator.demo932.Interface.
From SimpleC.EE.CAV.verify_20260704_22075225344_p070_strange_sort_list Require Import p070_strange_sort_list_goal.
Import p070_strange_sort_list.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p070_strange_sort_list_entail_wit_1 :
  p070_strange_sort_list_entail_wit_1.
Proof.
  pre_process.
  rewrite IntArray.seg_empty.
  sep_apply (IntArray.undef_full_to_undef_seg retval_3 lst_size_pre).
  split_pure_spatial.
  - cancel.
  - split_pures; repeat first [dump_pre_spatial; lia | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_2 :
  p070_strange_sort_list_entail_wit_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength lst_pre lst_size_pre input_l).
  Intros_p Hlen_input.
  replace (sublist 0 (i + 1) input_l)
    with (sublist 0 i input_l ++ Znth i input_l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; repeat first [dump_pre_spatial; lia | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_3 :
  p070_strange_sort_list_entail_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  rewrite (sublist_self input_l lst_size_pre) by exact (eq_sym Hlen).
  split_pure_spatial.
  - cancel.
  - split_pures; repeat first [dump_pre_spatial; lia | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_4 :
  p070_strange_sort_list_entail_wit_4.
Proof.
  pre_process.
  pose proof (Permutation_length H3) as Hperm.
  assert (Hlen_input : Zlength input_l = lst_size_pre).
  {
    rewrite Zlength_correct.
    rewrite Hperm.
    rewrite <- Zlength_correct.
    exact (eq_sym H).
  }
  assert (Hsorted_full : sorted_full_l = sorted_l_2).
  {
    rewrite <- H1.
    rewrite (sublist_self sorted_full_l lst_size_pre) by exact H0.
    reflexivity.
  }
  subst sorted_full_l.
  rewrite (sublist_self input_l lst_size_pre) by exact (eq_sym Hlen_input).
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel. cancel. cancel.
  - split_pures; repeat first [dump_pre_spatial; lia | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_5 :
  p070_strange_sort_list_entail_wit_5.
Proof.
  pre_process.
  Exists (strange_output_prefix lst_size_pre 0 sorted_l_2) sorted_l_2.
  rewrite IntArray.seg_empty.
  sep_apply (IntArray.undef_full_to_undef_seg data lst_size_pre).
  split_pure_spatial.
  - cancel.
  - split_pures;
      repeat first
        [ dump_pre_spatial; lia
        | dump_pre_spatial; assumption
        | dump_pre_spatial; reflexivity
        | dump_pre_spatial; unfold strange_output_prefix; simpl; reflexivity ].
    + dump_pre_spatial. intros Hlt. change (0 ÷ 2) with 0. split; [lia | exact Hlt].
    + dump_pre_spatial. intros Hlt. change (0 ÷ 2) with 0. split; lia.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_1 :
  p070_strange_sort_list_entail_wit_6_1.
Proof.
  pre_process.
  Exists (strange_output_prefix lst_size_pre (i + 1) sorted_l_2) sorted_l_2.
  split_pure_spatial.
  - assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    {
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    unfold strange_output_prefix at 1.
    rewrite Hnat. simpl.
    rewrite Z2Nat.id by lia.
    change (strange_output_prefix_nat lst_size_pre (Z.to_nat i) sorted_l_2)
      with (strange_output_prefix lst_size_pre i sorted_l_2).
    unfold strange_index.
    destruct (Z.eqb (Z.rem i 2) 0) eqn:Heqb.
    + rewrite <- H11.
      simpl.
      cancel. cancel. cancel.
    + apply Z.eqb_neq in Heqb.
      exfalso. apply Heqb. exact H.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros Hlt.
      assert (Hhalf : (i + 1) ÷ 2 = i ÷ 2).
      {
        symmetry.
        apply Z.quot_unique with (r := 1); try lia.
        pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
        lia.
      }
      rewrite Hhalf.
      apply H8.
      lia.
    + dump_pre_spatial.
      intros Hlt.
      assert (Hhalf : (i + 1) ÷ 2 = i ÷ 2).
      {
        symmetry.
        apply Z.quot_unique with (r := 1); try lia.
        pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
        lia.
      }
      rewrite Hhalf.
      apply H9.
      lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite H11 in H12.
      unfold strange_output_prefix in H12.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      {
        rewrite Z2Nat.inj_add by lia.
        replace (Z.to_nat 1) with 1%nat by reflexivity.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      unfold strange_output_prefix.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      rewrite Zlength_app. simpl.
      rewrite <- H12.
      rewrite Zlength_cons, Zlength_nil.
      simpl.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p070_strange_sort_list_entail_wit_6_2 :
  p070_strange_sort_list_entail_wit_6_2.
Proof.
  pre_process.
  Exists (strange_output_prefix lst_size_pre (i + 1) sorted_l_2) sorted_l_2.
  split_pure_spatial.
  - assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
    {
      rewrite Z2Nat.inj_add by lia.
      replace (Z.to_nat 1) with 1%nat by reflexivity.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    unfold strange_output_prefix at 1.
    rewrite Hnat. simpl.
    rewrite Z2Nat.id by lia.
    change (strange_output_prefix_nat lst_size_pre (Z.to_nat i) sorted_l_2)
      with (strange_output_prefix lst_size_pre i sorted_l_2).
    unfold strange_index.
    destruct (Z.eqb (Z.rem i 2) 0) eqn:Heqb.
    + apply Z.eqb_eq in Heqb.
      exfalso. apply H. exact Heqb.
    + rewrite <- H11.
      simpl.
      cancel. cancel. cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros Hlt.
      assert (Hrem : Z.rem i 2 = 1).
      {
        pose proof (Z.rem_bound_pos i 2 H6 ltac:(lia)) as Hbound.
        lia.
      }
      assert (Hhalf : (i + 1) ÷ 2 = i ÷ 2 + 1).
      {
        symmetry.
        apply Z.quot_unique with (r := 0); try lia.
        pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
        lia.
      }
      rewrite Hhalf.
      pose proof (H8 H0) as Hq.
      pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
      replace (Z.rem i 2) with 1 in Hqr by (symmetry; exact Hrem).
      lia.
    + dump_pre_spatial.
      intros Hlt.
      assert (Hrem : Z.rem i 2 = 1).
      {
        pose proof (Z.rem_bound_pos i 2 H6 ltac:(lia)) as Hbound.
        lia.
      }
      assert (Hhalf : (i + 1) ÷ 2 = i ÷ 2 + 1).
      {
        symmetry.
        apply Z.quot_unique with (r := 0); try lia.
        pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
        lia.
      }
      rewrite Hhalf.
      pose proof (H8 H0) as Hq.
      pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
      replace (Z.rem i 2) with 1 in Hqr by (symmetry; exact Hrem).
      lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite H11 in H12.
      unfold strange_output_prefix in H12.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      {
        rewrite Z2Nat.inj_add by lia.
        replace (Z.to_nat 1) with 1%nat by reflexivity.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      unfold strange_output_prefix.
      rewrite Hnat. simpl.
      rewrite Z2Nat.id by lia.
      rewrite Zlength_app. simpl.
      rewrite <- H12.
      rewrite Zlength_cons, Zlength_nil.
      simpl.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p070_strange_sort_list_return_wit_1 :
  p070_strange_sort_list_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen_input.
  assert (Hi : i = lst_size_pre) by lia.
  subst i.
  Exists prefix_l data_2.
  split_pure_spatial.
  - assert (Hlen_prefix : Zlength prefix_l = lst_size_pre) by lia.
    rewrite Hlen_prefix.
    sep_apply_l_atomic (IntArray.seg_to_full data_2 0 lst_size_pre prefix_l).
    replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
    rewrite Z.sub_0_r.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact (eq_sym Hi).
    + dump_pre_spatial.
      rewrite H10.
      rewrite Hi.
      rewrite (sublist_self input_l lst_size_pre) in H14 by exact (eq_sym Hlen_input).
      unfold strange_output in H14.
      exact H14.
Qed.

Lemma proof_of_p070_strange_sort_list_partial_solve_wit_6_pure :
  p070_strange_sort_list_partial_solve_wit_6_pure.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen_input.
  split_pures.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. lia.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. exact (eq_sym Hlen_input).
Qed.
