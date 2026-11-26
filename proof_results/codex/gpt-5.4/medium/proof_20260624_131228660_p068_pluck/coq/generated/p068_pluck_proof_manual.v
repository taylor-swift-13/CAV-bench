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
From SimpleC.EE.CAV.proof_20260624_131228660_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Left.
  Left.
  Right.
  Exists (@nil Z) 0.
  change (sublist 0 0 input_l) with (@nil Z).
  unfold pluck_loop_state, pluck_prefix_result.
  simpl.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_full retval_2 2).
  - split_pures; dump_pre_spatial; simpl; try lia; try reflexivity; try (split; [lia | reflexivity]); try exact H0; try exact H; try exact H1; try exact H2; try exact H3; try exact H5.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hscan_snoc :
    forall start prefix x best,
      pluck_scan_from start (prefix ++ x :: nil) best =
      pluck_update x (start + Zlength prefix) (pluck_scan_from start prefix best)).
  {
    intros start prefix.
    revert start.
    induction prefix as [| a prefix IH]; intros start x best; simpl.
    - change (Zlength (@nil Z)) with 0.
      replace (start + 0) with start by (lia).
      reflexivity.
    - rewrite (IH (start + 1) x (pluck_update a start best)).
      replace (start + Zlength (a :: prefix)) with (start + 1 + Zlength prefix).
      2: { rewrite Zlength_cons. lia. }
      reflexivity.
  }
  assert (Hstep :
    pluck_prefix_result input_l (i + 1) =
    pluck_update (Znth i input_l 0) i (pluck_prefix_result input_l i)).
  {
    unfold pluck_prefix_result.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite (Hscan_snoc 0 (sublist 0 i input_l) (Znth i input_l 0) nil).
    replace (0 + Zlength (sublist 0 i input_l)) with i by (rewrite Zlength_sublist0; lia).
    reflexivity.
  }
  Left.
  Right.
  Exists (Znth i input_l 0) i (cons (Znth i input_l 0) (cons i nil)) 2.
  unfold pluck_loop_state in H13.
  destruct H13 as [_ H13].
  rewrite <- H13 in Hstep.
  rewrite H15 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    rewrite (IntArray.full_unfold data 2 (i :: nil) (Znth i input_l 0)).
    sep_apply (IntArray.seg_single data 1 i).
    replace (1 + 1) with 2 by lia.
    cancel (((data + (0 * sizeof (INT))) # Int |-> Znth i input_l 0)).
    cancel (IntArray.seg data 1 2 (i :: nil)).
  - dump_pre_spatial.
    repeat split; simpl; try lia; try reflexivity; try exact H1; try exact H2; try exact H3; try exact H4; try exact H5; try exact H12.
    unfold pluck_loop_state.
    split; [lia |].
    rewrite Hstep. simpl. reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hscan_snoc :
    forall start prefix x best,
      pluck_scan_from start (prefix ++ x :: nil) best =
      pluck_update x (start + Zlength prefix) (pluck_scan_from start prefix best)).
  {
    intros start prefix.
    revert start.
    induction prefix as [| a prefix IH]; intros start x best; simpl.
    - change (Zlength (@nil Z)) with 0.
      replace (start + 0) with start by (lia).
      reflexivity.
    - rewrite (IH (start + 1) x (pluck_update a start best)).
      replace (start + Zlength (a :: prefix)) with (start + 1 + Zlength prefix).
      2: { rewrite Zlength_cons. lia. }
      reflexivity.
  }
  assert (Hstep :
    pluck_prefix_result input_l (i + 1) =
    pluck_update (Znth i input_l 0) i (pluck_prefix_result input_l i)).
  {
    unfold pluck_prefix_result.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite (Hscan_snoc 0 (sublist 0 i input_l) (Znth i input_l 0) nil).
    replace (0 + Zlength (sublist 0 i input_l)) with i by (rewrite Zlength_sublist0; lia).
    reflexivity.
  }
  Left.
  Right.
  Exists (Znth i input_l 0) i
    (cons (Znth i input_l 0) (cons i nil)) 2.
  unfold pluck_loop_state in H14.
  destruct H14 as [_ H14].
  rewrite <- H14 in Hstep.
  rewrite H16 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data 2 (replace_Znth 1 i (replace_Znth 0 (Znth i input_l 0) output_l_2))).
  - repeat split; try lia.
    + exact H6.
    + rewrite Hstep.
      simpl.
      rewrite H16.
      reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hscan_snoc :
    forall start prefix x best,
      pluck_scan_from start (prefix ++ x :: nil) best =
      pluck_update x (start + Zlength prefix) (pluck_scan_from start prefix best)).
  {
    intros start prefix.
    revert start.
    induction prefix as [| a prefix IH]; intros start x best; simpl.
    - change (Zlength (@nil Z)) with 0.
      replace (start + 0) with start by (lia).
      reflexivity.
    - rewrite (IH (start + 1) x (pluck_update a start best)).
      replace (start + Zlength (a :: prefix)) with (start + 1 + Zlength prefix).
      2: { rewrite Zlength_cons. lia. }
      reflexivity.
  }
  assert (Hstep :
    pluck_prefix_result input_l (i + 1) =
    pluck_update (Znth i input_l 0) i (pluck_prefix_result input_l i)).
  {
    unfold pluck_prefix_result.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite (Hscan_snoc 0 (sublist 0 i input_l) (Znth i input_l 0) nil).
    replace (0 + Zlength (sublist 0 i input_l)) with i by (rewrite Zlength_sublist0; lia).
    reflexivity.
  }
  Left.
  Left.
  Right.
  Exists (@nil Z) 0.
  unfold pluck_loop_state in H13.
  destruct H13 as [_ H13].
  rewrite <- H13 in Hstep.
  rewrite H15 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_full data 2).
  - repeat split; try lia.
    + exact H5.
    + rewrite Hstep. simpl. reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hscan_snoc :
    forall start prefix x best,
      pluck_scan_from start (prefix ++ x :: nil) best =
      pluck_update x (start + Zlength prefix) (pluck_scan_from start prefix best)).
  {
    intros start prefix.
    revert start.
    induction prefix as [| a prefix IH]; intros start x best; simpl.
    - change (Zlength (@nil Z)) with 0.
      replace (start + 0) with start by (lia).
      reflexivity.
    - rewrite (IH (start + 1) x (pluck_update a start best)).
      replace (start + Zlength (a :: prefix)) with (start + 1 + Zlength prefix).
      2: { rewrite Zlength_cons. lia. }
      reflexivity.
  }
  assert (Hstep :
    pluck_prefix_result input_l (i + 1) =
    pluck_update (Znth i input_l 0) i (pluck_prefix_result input_l i)).
  {
    unfold pluck_prefix_result.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite (Hscan_snoc 0 (sublist 0 i input_l) (Znth i input_l 0) nil).
    replace (0 + Zlength (sublist 0 i input_l)) with i by (rewrite Zlength_sublist0; lia).
    reflexivity.
  }
  Left.
  Right.
  Exists value_2 index_2 output_l_2 2.
  unfold pluck_loop_state in H14.
  destruct H14 as [_ H14].
  rewrite <- H14 in Hstep.
  rewrite H16 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data 2 output_l_2).
  - repeat split; try lia.
    + exact H6.
    + rewrite Hstep.
      simpl.
      rewrite H16.
      reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_5 : p068_pluck_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hscan_snoc :
    forall start prefix x best,
      pluck_scan_from start (prefix ++ x :: nil) best =
      pluck_update x (start + Zlength prefix) (pluck_scan_from start prefix best)).
  {
    intros start prefix.
    revert start.
    induction prefix as [| a prefix IH]; intros start x best; simpl.
    - change (Zlength (@nil Z)) with 0.
      replace (start + 0) with start by (lia).
      reflexivity.
    - rewrite (IH (start + 1) x (pluck_update a start best)).
      replace (start + Zlength (a :: prefix)) with (start + 1 + Zlength prefix).
      2: { rewrite Zlength_cons. lia. }
      reflexivity.
  }
  assert (Hstep :
    pluck_prefix_result input_l (i + 1) =
    pluck_update (Znth i input_l 0) i (pluck_prefix_result input_l i)).
  {
    unfold pluck_prefix_result.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite (Hscan_snoc 0 (sublist 0 i input_l) (Znth i input_l 0) nil).
    replace (0 + Zlength (sublist 0 i input_l)) with i by (rewrite Zlength_sublist0; lia).
    reflexivity.
  }
  Left.
  Right.
  Exists value_2 index_2 output_l_2 2.
  unfold pluck_loop_state in H15.
  destruct H15 as [_ H15].
  rewrite <- H15 in Hstep.
  rewrite H17 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data 2 output_l_2).
  - repeat split; try lia.
    + exact H7.
    + rewrite Hstep.
      simpl.
      rewrite H17.
      reflexivity.
Qed.

Lemma proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  Left.
  Exists data_2 (@nil Z) 0.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    rewrite (IntArray.seg_empty data_2 0 0).
    sep_apply IntArray.undef_full_to_undef_seg.
    cancel (IntArray.undef_seg data_2 0 2).
  - repeat split; try lia.
    + split.
      * exact H5.
      * unfold pluck_best_spec.
        intros x HIn.
        rewrite H15 in HIn.
        contradiction.
Qed.

Lemma proof_of_p068_pluck_return_wit_2 : p068_pluck_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia.
  subst i.
  Right.
  Exists data_2 output_l_2 2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    sep_apply IntArray.full_to_seg.
    rewrite (IntArray.undef_seg_empty data_2 2).
    rewrite sepcon_emp_equiv.
    cancel (IntArray.seg data_2 0 2 output_l_2).
  - repeat split; try lia.
    + split.
      * exact H6.
      * unfold pluck_best_spec.
        exists (Z.to_nat index).
        repeat split.
        -- lia.
        -- rewrite H16.
           simpl.
           destruct (Z.to_nat index) eqn:Hz; simpl; try reflexivity.
           destruct n; simpl; reflexivity.
        -- rewrite H16. simpl.
           exact H.
        -- intros x HIn HEven.
           rewrite H16 in HIn.
           simpl in HIn.
           destruct HIn as [Hx | [Hx | []]]; subst; lia.
        -- intros j Hj.
           rewrite H16.
           simpl.
           destruct j; [lia | discriminate].
Qed.
