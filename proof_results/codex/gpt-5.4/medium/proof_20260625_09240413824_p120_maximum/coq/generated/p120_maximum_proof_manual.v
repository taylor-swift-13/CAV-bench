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
From SimpleC.EE.CAV.proof_20260625_09240413824_p120_maximum Require Import p120_maximum_goal.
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
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 arr_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.undef_seg retval_2 0 arr_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold copy_prefix, sublist.
      simpl.
      reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Proof.
  pre_process.
  Exists (app tmp_l_2 (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.seg tmp 0 (i + 1)
              (app tmp_l_2 (cons (Znth i input_l 0) nil))).
    cancel (IntArray.undef_seg tmp (i + 1) arr_size_pre).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
    + dump_pre_spatial.
      subst tmp_l_2.
      unfold copy_prefix.
      assert (HZnth : Znth i input_l i = Znth i input_l 0).
      { apply Znth_indep. rewrite <- H7. lia. }
      rewrite (sublist_split 0 (i + 1) i) by lia.
      rewrite (sublist_single i) by lia.
      rewrite HZnth.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  assert (Htmp : tmp_l = input_l).
  {
    rewrite H12.
    assert (Hprefix : copy_prefix input_l arr_size_pre = input_l).
    {
      rewrite H7.
      unfold copy_prefix, sublist.
      simpl.
      rewrite Zlength_correct.
      rewrite Nat2Z.id.
      rewrite firstn_all.
      reflexivity.
    }
    rewrite <- Hi in Hprefix.
    exact Hprefix.
  }
  rewrite Htmp in *.
  split_pure_spatial.
  - rewrite <- Hi.
    rewrite IntArray.undef_seg_empty.
    entailer!.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Proof.
  pre_process.
  assert (Hfull : sorted_l_2 = sorted_full_l).
  {
    rewrite <- H5.
    rewrite H0.
    unfold sublist.
    simpl.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_all.
    reflexivity.
  }
  Exists sorted_full_l.
  subst sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> 0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full tmp arr_size_pre sorted_full_l).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. rewrite <- Hfull. exact H6.
    + dump_pre_spatial. rewrite <- Hfull. exact H7.
Qed.

Lemma proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Proof.
  pre_process.
  Exists (@nil Z). Exists sorted_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval k_pre).
  rewrite (IntArray.seg_empty retval 0 0).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.undef_seg retval 0 k_pre).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold maximum_output_prefix.
      rewrite Z.add_0_r.
      rewrite Zsublist_nil by lia.
      reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_6 : p120_maximum_entail_wit_6.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth ((arr_size_pre - k_pre) + i) sorted_l_2 0) nil)).
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.seg data 0 (i + 1)
              (app output_l_2 (cons (Znth ((arr_size_pre - k_pre) + i) sorted_l_2 0) nil))).
    cancel (IntArray.undef_seg data (i + 1) k_pre).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H15. lia.
    + dump_pre_spatial.
      subst output_l_2.
      unfold maximum_output_prefix.
      assert (HZnth : Znth ((arr_size_pre - k_pre) + i) sorted_l_2 ((arr_size_pre - k_pre) + i) =
                      Znth ((arr_size_pre - k_pre) + i) sorted_l_2 0).
      { apply Znth_indep. rewrite <- H9. lia. }
      rewrite (sublist_split (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1))
                 (arr_size_pre - k_pre + i)) by lia.
      replace (arr_size_pre - k_pre + (i + 1))
        with (((arr_size_pre - k_pre) + i) + 1) by lia.
      rewrite (sublist_single ((arr_size_pre - k_pre) + i)) by lia.
      rewrite HZnth.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_7 : p120_maximum_entail_wit_7.
Proof.
  pre_process.
  assert (Hi : i = k_pre) by lia.
  subst i.
  Exists output_l_2. Exists sorted_l_2.
  assert (Hout : output_l_2 = sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2).
  {
    rewrite H16.
    unfold maximum_output_prefix.
    rewrite Hi.
    replace (arr_size_pre - k_pre + k_pre) with arr_size_pre by lia.
    reflexivity.
  }
  assert (Hskipn_sorted : forall n l, Sorted Z.le l -> Sorted Z.le (skipn n l)).
  {
    induction n; intros l Hsorted; simpl; auto.
    destruct l as [|a l']; simpl; auto.
    apply IHn.
    apply (proj1 (Sorted_inv Hsorted)).
  }
  assert (Hsplit_order :
    forall pref suff y x,
      StronglySorted Z.le (pref ++ suff) ->
      In y pref ->
      In x suff ->
      y <= x).
  {
    intros pref.
    induction pref as [|a pref IH]; intros suff y x Hsorted Hy Hx.
    - inversion Hy.
    - simpl in Hy.
      inversion Hsorted as [| ? ? Hsorted_tail Hforall]; subst.
      destruct Hy as [Hy | Hy].
      + subst y.
        apply Forall_forall with (x := x) in Hforall.
        2: apply in_or_app; right; exact Hx.
        exact Hforall.
      + apply IH with (suff := suff).
        * exact Hsorted_tail.
        * exact Hy.
        * exact Hx.
  }
  assert (Hsorted_suffix : Sorted Z.le output_l_2).
  {
    rewrite Hout.
    unfold sublist.
    rewrite H9.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_all.
    apply Hskipn_sorted.
    simpl in H11.
    exact H11.
  }
  split_pure_spatial.
  - rewrite <- Hi.
    rewrite IntArray.undef_seg_empty.
    entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. symmetry. exact Hi.
    + dump_pre_spatial.
      unfold problem_120_spec.
      split.
      * exact Hi.
      * split.
        { exact Hsorted_suffix. }
        exists (sublist 0 (arr_size_pre - k_pre) sorted_l_2).
        split.
        { rewrite Hout.
          assert (Hpartition :
            sublist 0 (arr_size_pre - k_pre) sorted_l_2 ++ output_l_2 = sorted_l_2).
          {
            rewrite Hout.
            rewrite <- (sublist_split 0 arr_size_pre (arr_size_pre - k_pre) sorted_l_2) by lia.
            rewrite H9.
            unfold sublist.
            simpl.
            rewrite Zlength_correct.
            rewrite Nat2Z.id.
            rewrite firstn_all.
            reflexivity.
          }
          assert (HPerm :
            Permutation
              (sublist 0 (arr_size_pre - k_pre) sorted_l_2 ++
               sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2) input_l).
          {
            rewrite <- Hout.
            rewrite Hpartition.
            apply Permutation_sym.
            exact H12.
          }
          eapply Permutation_trans.
          - apply Permutation_app_comm.
          - exact HPerm.
        }
        intros x y Hx Hy.
        rewrite Hout in Hx.
        unfold sublist in Hx, Hy.
        rewrite H9 in Hx.
        rewrite Zlength_correct in Hx.
        rewrite Nat2Z.id in Hx.
        rewrite firstn_all in Hx.
        simpl in Hy.
        replace (Z.to_nat (Z.of_nat (Datatypes.length sorted_l_2) - k_pre))
          with (Z.to_nat (arr_size_pre - k_pre)) in Hx.
        2: { rewrite H9, Zlength_correct. lia. }
        assert (Hstrong : StronglySorted Z.le sorted_l_2).
        { apply Sorted_StronglySorted.
          intros ? ? ?; lia.
          exact H11.
        }
        assert (Hdecomp :
          firstn (Z.to_nat (arr_size_pre - k_pre)) sorted_l_2 ++
          skipn (Z.to_nat (arr_size_pre - k_pre)) sorted_l_2 = sorted_l_2).
        { apply firstn_skipn. }
        eapply Hsplit_order with
          (pref := firstn (Z.to_nat (arr_size_pre - k_pre)) sorted_l_2)
          (suff := skipn (Z.to_nat (arr_size_pre - k_pre)) sorted_l_2).
        { rewrite Hdecomp. exact Hstrong. }
        { exact Hy. }
        { exact Hx. }
Qed.

Lemma proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Proof.
  pre_process.
  assert (Hk : k_pre = 0) by lia.
  subst k_pre.
  Exists (@nil Z). Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 0).
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    rewrite (IntArray.full_empty retval_2 0).
    entailer!.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_120_spec.
      split.
      * reflexivity.
      * split.
        { constructor. }
        exists input_l.
        split.
        { simpl. reflexivity. }
        intros x y HIn.
        inversion HIn.
Qed.
