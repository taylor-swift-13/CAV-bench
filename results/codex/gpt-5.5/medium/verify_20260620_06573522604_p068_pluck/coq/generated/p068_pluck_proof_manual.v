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
From SimpleC.EE.CAV.verify_20260620_06573522604_p068_pluck Require Import p068_pluck_goal.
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
  Right.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 2).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold pluck_loop_state, pluck_prefix_result, sublist.
    simpl.
    try split; try lia; reflexivity.
Qed. 

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof.
  pre_process.
  assert (pluck_scan_from_app_single_tmp :
    forall (l : list Z) (x start : Z) (best : list Z),
      pluck_scan_from start (l ++ x :: nil) best =
      pluck_update x (start + Zlength l) (pluck_scan_from start l best)).
  { induction l as [| a l IH]; intros.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl. rewrite IH.
      replace (start + Zlength (a :: l)) with (start + 1 + Zlength l)
        by (rewrite Zlength_cons; lia).
      reflexivity. }
  assert (pluck_prefix_result_succ_tmp :
    forall (arr : list Z) (i : Z),
      0 <= i < Zlength arr ->
      pluck_prefix_result arr (i + 1) =
      pluck_update (Znth i arr 0) i (pluck_prefix_result arr i)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    replace (sublist 0 (i0 + 1) arr0)
      with (sublist 0 i0 arr0 ++ Znth i0 arr0 0 :: nil).
    - rewrite pluck_scan_from_app_single_tmp.
      rewrite Zlength_sublist by lia.
      replace (0 + (i0 - 0)) with i0 by lia.
      reflexivity.
    - rewrite (sublist_split 0 (i0 + 1) i0 arr0) by lia.
      rewrite (sublist_single 0 i0 arr0) by lia.
      reflexivity. }
  destruct H6 as [_ Hprefix].
  Left.
  Exists ((Znth i input_l 0) :: i :: nil).
  sep_apply_l_atomic (IntArray.undef_missing_i_to_undef_seg_head data 1 2).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic (IntArray.seg_single data 0 (Znth i input_l 0)).
    sep_apply_l_atomic (IntArray.seg_single data 1 i).
    change (1 + 1) with 2.
    change (0 + 1) with 1.
    sep_apply (IntArray.seg_merge_to_seg data 0 1 2
                 ((Znth i input_l 0) :: nil) (i :: nil)).
    2: { lia. }
    simpl.
    rewrite IntArray.undef_seg_empty.
    split_pure_spatial.
    + cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
      cancel (IntArray.full arr_pre arr_size_pre input_l).
      cancel (IntArray.seg data 0 2 (Znth i input_l 0 :: i :: nil)).
    + split_pures; dump_pre_spatial; try assumption; try lia.
      * rewrite Zlength_cons, Zlength_cons, Zlength_nil. lia.
      * unfold pluck_loop_state.
        split.
        -- lia.
        -- rewrite pluck_prefix_result_succ_tmp by lia.
           rewrite <- Hprefix.
           unfold pluck_update.
           rewrite H.
           reflexivity.
Qed. 

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof.
  pre_process.
  assert (pluck_scan_from_app_single_tmp :
    forall (l : list Z) (x start : Z) (best : list Z),
      pluck_scan_from start (l ++ x :: nil) best =
      pluck_update x (start + Zlength l) (pluck_scan_from start l best)).
  { induction l as [| a l IH]; intros.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl. rewrite IH.
      replace (start + Zlength (a :: l)) with (start + 1 + Zlength l)
        by (rewrite Zlength_cons; lia).
      reflexivity. }
  assert (pluck_prefix_result_succ_tmp :
    forall (arr : list Z) (i : Z),
      0 <= i < Zlength arr ->
      pluck_prefix_result arr (i + 1) =
      pluck_update (Znth i arr 0) i (pluck_prefix_result arr i)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    replace (sublist 0 (i0 + 1) arr0)
      with (sublist 0 i0 arr0 ++ Znth i0 arr0 0 :: nil).
    - rewrite pluck_scan_from_app_single_tmp.
      rewrite Zlength_sublist by lia.
      replace (0 + (i0 - 0)) with i0 by lia.
      reflexivity.
    - rewrite (sublist_split 0 (i0 + 1) i0 arr0) by lia.
      rewrite (sublist_single 0 i0 arr0) by lia.
      reflexivity. }
  assert (replace_Znth_0_cons_tmp :
    forall (a x : Z) (xs : list Z),
      replace_Znth 0 a (x :: xs) = a :: xs).
  { intros. reflexivity. }
  assert (replace_Znth_1_two_tmp :
    forall (a x y : Z),
      replace_Znth 1 a (x :: y :: nil) = x :: a :: nil).
  { intros. unfold replace_Znth. simpl. reflexivity. }
  match goal with
  | Hlt : Znth i input_l 0 < Znth (0 - 0) output_l_2 0 |- _ =>
      pose proof Hlt as Hlt_current
  end.
  match goal with
  | Heven : Znth i input_l 0 % 2 = 0 |- _ =>
      pose proof Heven as Heven_current
  end.
  match goal with
  | Hlen : 2 = Zlength output_l_2 |- _ =>
      pose proof Hlen as Hout_len
  end.
  match goal with
  | Hloop : pluck_loop_state input_l i output_l_2 |- _ =>
      destruct Hloop as [_ Hprefix]
  end.
  Left.
  Exists (replace_Znth 1 i (replace_Znth 0 (Znth i input_l 0) output_l_2)).
  sep_apply_l_atomic
    (IntArray.full_to_seg data 2
       (replace_Znth 1 i (replace_Znth 0 (Znth i input_l 0) output_l_2))).
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data 0 2
              (replace_Znth 1 i (replace_Znth 0 (Znth i input_l 0) output_l_2))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite !Zlength_replace_Znth. lia.
    + unfold pluck_loop_state.
      split.
      * lia.
      * rewrite pluck_prefix_result_succ_tmp by lia.
        rewrite <- Hprefix.
        unfold pluck_update.
        rewrite Heven_current.
        destruct output_l_2 as [| old output_tail].
        { rewrite Zlength_nil in Hout_len. exfalso; lia. }
        destruct output_tail as [| old_idx output_tail].
        { rewrite Zlength_cons, Zlength_nil in Hout_len. exfalso; lia. }
        destruct output_tail as [| extra rest].
        2: { repeat rewrite Zlength_cons in Hout_len.
             pose proof (Zlength_nonneg rest). exfalso; lia. }
        replace (0 - 0) with 0 in Hlt_current by lia.
        simpl in Hlt_current.
        destruct (Z.ltb_spec (Znth i input_l 0) old).
        -- rewrite replace_Znth_0_cons_tmp.
           rewrite replace_Znth_1_two_tmp.
           reflexivity.
        -- rewrite Znth0_cons in Hlt_current.
           exfalso; lia.
Qed. 

Lemma proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Proof.
  pre_process.
  assert (pluck_scan_from_app_single_tmp :
    forall (l : list Z) (x start : Z) (best : list Z),
      pluck_scan_from start (l ++ x :: nil) best =
      pluck_update x (start + Zlength l) (pluck_scan_from start l best)).
  { induction l as [| a l IH]; intros.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl. rewrite IH.
      replace (start + Zlength (a :: l)) with (start + 1 + Zlength l)
        by (rewrite Zlength_cons; lia).
      reflexivity. }
  assert (pluck_prefix_result_succ_tmp :
    forall (arr : list Z) (i : Z),
      0 <= i < Zlength arr ->
      pluck_prefix_result arr (i + 1) =
      pluck_update (Znth i arr 0) i (pluck_prefix_result arr i)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    replace (sublist 0 (i0 + 1) arr0)
      with (sublist 0 i0 arr0 ++ Znth i0 arr0 0 :: nil).
    - rewrite pluck_scan_from_app_single_tmp.
      rewrite Zlength_sublist by lia.
      replace (0 + (i0 - 0)) with i0 by lia.
      reflexivity.
    - rewrite (sublist_split 0 (i0 + 1) i0 arr0) by lia.
      rewrite (sublist_single 0 i0 arr0) by lia.
      reflexivity. }
  match goal with
  | Hodd : Znth i input_l 0 % 2 <> 0 |- _ => pose proof Hodd as Hodd_current
  end.
  match goal with
  | Hloop : pluck_loop_state input_l i output_l_2 |- _ =>
      destruct Hloop as [_ Hprefix]
  end.
  Left.
  Exists output_l_2.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data 0 2 output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold pluck_loop_state.
    split.
    + lia.
    + rewrite pluck_prefix_result_succ_tmp by lia.
      rewrite <- Hprefix.
      unfold pluck_update.
      destruct (Z.eqb_spec (Znth i input_l 0 % 2) 0); [lia | reflexivity].
Qed. 

Lemma proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Proof.
  pre_process.
  assert (pluck_scan_from_app_single_tmp :
    forall (l : list Z) (x start : Z) (best : list Z),
      pluck_scan_from start (l ++ x :: nil) best =
      pluck_update x (start + Zlength l) (pluck_scan_from start l best)).
  { induction l as [| a l IH]; intros.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl. rewrite IH.
      replace (start + Zlength (a :: l)) with (start + 1 + Zlength l)
        by (rewrite Zlength_cons; lia).
      reflexivity. }
  assert (pluck_prefix_result_succ_tmp :
    forall (arr : list Z) (i : Z),
      0 <= i < Zlength arr ->
      pluck_prefix_result arr (i + 1) =
      pluck_update (Znth i arr 0) i (pluck_prefix_result arr i)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    replace (sublist 0 (i0 + 1) arr0)
      with (sublist 0 i0 arr0 ++ Znth i0 arr0 0 :: nil).
    - rewrite pluck_scan_from_app_single_tmp.
      rewrite Zlength_sublist by lia.
      replace (0 + (i0 - 0)) with i0 by lia.
      reflexivity.
    - rewrite (sublist_split 0 (i0 + 1) i0 arr0) by lia.
      rewrite (sublist_single 0 i0 arr0) by lia.
      reflexivity. }
  match goal with
  | Hodd : Znth i input_l 0 % 2 <> 0 |- _ => pose proof Hodd as Hodd_current
  end.
  match goal with
  | Hloop : pluck_loop_state input_l i nil |- _ =>
      destruct Hloop as [_ Hprefix]
  end.
  Right.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.undef_seg data 0 2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold pluck_loop_state.
    split.
    + lia.
    + rewrite pluck_prefix_result_succ_tmp by lia.
      rewrite <- Hprefix.
      unfold pluck_update.
      destruct (Z.eqb_spec (Znth i input_l 0 % 2) 0); [lia | reflexivity].
Qed. 

Lemma proof_of_p068_pluck_entail_wit_2_5 : p068_pluck_entail_wit_2_5.
Proof.
  pre_process.
  assert (pluck_scan_from_app_single_tmp :
    forall (l : list Z) (x start : Z) (best : list Z),
      pluck_scan_from start (l ++ x :: nil) best =
      pluck_update x (start + Zlength l) (pluck_scan_from start l best)).
  { induction l as [| a l IH]; intros.
    - simpl. rewrite Z.add_0_r. reflexivity.
    - simpl. rewrite IH.
      replace (start + Zlength (a :: l)) with (start + 1 + Zlength l)
        by (rewrite Zlength_cons; lia).
      reflexivity. }
  assert (pluck_prefix_result_succ_tmp :
    forall (arr : list Z) (i : Z),
      0 <= i < Zlength arr ->
      pluck_prefix_result arr (i + 1) =
      pluck_update (Znth i arr 0) i (pluck_prefix_result arr i)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    replace (sublist 0 (i0 + 1) arr0)
      with (sublist 0 i0 arr0 ++ Znth i0 arr0 0 :: nil).
    - rewrite pluck_scan_from_app_single_tmp.
      rewrite Zlength_sublist by lia.
      replace (0 + (i0 - 0)) with i0 by lia.
      reflexivity.
    - rewrite (sublist_split 0 (i0 + 1) i0 arr0) by lia.
      rewrite (sublist_single 0 i0 arr0) by lia.
      reflexivity. }
  match goal with
  | Hge : Znth i input_l 0 >= Znth (0 - 0) output_l_2 0 |- _ =>
      pose proof Hge as Hge_current
  end.
  match goal with
  | Heven : Znth i input_l 0 % 2 = 0 |- _ =>
      pose proof Heven as Heven_current
  end.
  match goal with
  | Hlen : 2 = Zlength output_l_2 |- _ =>
      pose proof Hlen as Hout_len
  end.
  match goal with
  | Hloop : pluck_loop_state input_l i output_l_2 |- _ =>
      destruct Hloop as [_ Hprefix]
  end.
  Left.
  Exists output_l_2.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data 0 2 output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold pluck_loop_state.
    split.
    + lia.
    + rewrite pluck_prefix_result_succ_tmp by lia.
      rewrite <- Hprefix.
      unfold pluck_update.
      rewrite Heven_current.
      destruct output_l_2 as [| old output_tail].
      { rewrite Zlength_nil in Hout_len. exfalso; lia. }
      destruct output_tail as [| old_idx output_tail].
      { rewrite Zlength_cons, Zlength_nil in Hout_len. exfalso; lia. }
      destruct output_tail as [| extra rest].
      2: { repeat rewrite Zlength_cons in Hout_len.
           pose proof (Zlength_nonneg rest). exfalso; lia. }
      replace (0 - 0) with 0 in Hge_current by lia.
      rewrite Znth0_cons in Hge_current.
      destruct (Z.ltb_spec (Znth i input_l 0) old).
      * exfalso; lia.
      * reflexivity.
Qed. 

Lemma proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Proof.
  pre_process.
  assert (pluck_update_best_spec_tmp :
    forall (base : Z) (processed best : list Z) (x : Z),
      pluck_best_spec base processed best ->
      pluck_best_spec base (processed ++ x :: nil)
        (pluck_update x (base + Zlength processed) best)).
  { intros base processed best x Hbest.
    unfold pluck_update.
    destruct (Z.eqb_spec (Z.rem x 2) 0) as [Heven | Hodd].
    - destruct best as [| value best_tail].
      + unfold pluck_best_spec in *.
        exists (length processed).
        repeat split.
        * rewrite Zlength_correct. lia.
        * rewrite nth_error_app2 by lia.
          replace (length processed - length processed)%nat with 0%nat by lia.
          reflexivity.
        * exact Heven.
        * intros y Hy Hy_even.
          apply in_app_or in Hy as [Hy | [Hy | []]].
          -- exfalso. exact (Hbest y Hy Hy_even).
          -- subst y. lia.
        * intros j Hj Hnth_eq.
          assert (Hin_x : In x processed).
          { rewrite app_nth1 in Hnth_eq by lia.
            rewrite <- Hnth_eq.
            apply nth_In. lia. }
          exact (Hbest x Hin_x Heven).
      + destruct best_tail as [| index best_tail]; [contradiction|].
        destruct best_tail as [| extra rest]; [| contradiction].
        unfold pluck_best_spec in Hbest.
        destruct Hbest as [idx [Hindex [Hnth [Hvalue_even [Hmin Hfirst]]]]].
        destruct (Z.ltb_spec x value) as [Hlt | Hnlt].
        * unfold pluck_best_spec.
          exists (length processed).
          repeat split.
          -- rewrite Zlength_correct. lia.
          -- rewrite nth_error_app2 by lia.
             replace (length processed - length processed)%nat with 0%nat by lia.
             reflexivity.
          -- exact Heven.
          -- intros y Hy Hy_even.
             apply in_app_or in Hy as [Hy | [Hy | []]].
             ++ specialize (Hmin y Hy Hy_even). lia.
             ++ subst y. lia.
          -- intros j Hj Hnth_eq.
             assert (Hin_x : In x processed).
             { rewrite app_nth1 in Hnth_eq by lia.
               rewrite <- Hnth_eq.
               apply nth_In. lia. }
             specialize (Hmin x Hin_x Heven). lia.
        * unfold pluck_best_spec.
          exists idx.
          assert (Hidx_len : (idx < length processed)%nat).
          { apply nth_error_Some. rewrite Hnth. discriminate. }
          repeat split.
          -- exact Hindex.
          -- rewrite nth_error_app1 by exact Hidx_len. exact Hnth.
          -- exact Hvalue_even.
          -- intros y Hy Hy_even.
             apply in_app_or in Hy as [Hy | [Hy | []]].
             ++ exact (Hmin y Hy Hy_even).
             ++ subst y. lia.
          -- intros j Hj.
             rewrite app_nth1 by lia.
             exact (Hfirst j Hj).
    - destruct best as [| value best_tail].
      + unfold pluck_best_spec in *.
        intros y Hy.
        apply in_app_or in Hy as [Hy | [Hy | []]].
        * exact (Hbest y Hy).
        * subst y. exact Hodd.
      + destruct best_tail as [| index best_tail]; [contradiction|].
        destruct best_tail as [| extra rest]; [| contradiction].
        unfold pluck_best_spec in Hbest |- *.
        destruct Hbest as [idx [Hindex [Hnth [Hvalue_even [Hmin Hfirst]]]]].
        exists idx.
        assert (Hidx_len : (idx < length processed)%nat).
        { apply nth_error_Some. rewrite Hnth. discriminate. }
        repeat split.
        * exact Hindex.
        * rewrite nth_error_app1 by exact Hidx_len. exact Hnth.
        * exact Hvalue_even.
        * intros y Hy Hy_even.
          apply in_app_or in Hy as [Hy | [Hy | []]].
          -- exact (Hmin y Hy Hy_even).
          -- subst y. contradiction.
        * intros j Hj.
          rewrite app_nth1 by lia.
          exact (Hfirst j Hj). }
  assert (pluck_scan_from_best_spec_tmp :
    forall (rest : list Z) (start base : Z) (processed best : list Z),
      start = base + Zlength processed ->
      pluck_best_spec base processed best ->
      pluck_best_spec base (processed ++ rest)
        (pluck_scan_from start rest best)).
  { induction rest as [| x xs IH]; intros start base processed best Hstart Hbest.
    - simpl. rewrite app_nil_r. exact Hbest.
    - simpl.
      replace (processed ++ x :: xs) with ((processed ++ x :: nil) ++ xs)
        by (rewrite <- app_assoc; reflexivity).
      eapply IH.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      + rewrite Hstart.
        apply pluck_update_best_spec_tmp.
        exact Hbest. }
  assert (pluck_prefix_result_best_spec_tmp :
    forall (arr : list Z) (i0 : Z),
      0 <= i0 <= Zlength arr ->
      pluck_best_spec 0 (sublist 0 i0 arr) (pluck_prefix_result arr i0)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    change (sublist 0 i0 arr0) with (@nil Z ++ sublist 0 i0 arr0) at 1.
    eapply pluck_scan_from_best_spec_tmp.
    - rewrite Zlength_nil. lia.
    - unfold pluck_best_spec.
      intros y Hy. contradiction. }
  assert (pluck_loop_state_at_end_spec_tmp :
    forall (arr output : list Z) (i0 : Z),
      list_nonnegative arr ->
      i0 >= Zlength arr ->
      pluck_loop_state arr i0 output ->
      problem_68_spec arr output).
  { intros arr0 output i0 Hnonneg Hend Hloop.
    unfold problem_68_spec.
    split; [exact Hnonneg|].
    destruct Hloop as [Hrange Houtput].
    assert (Hi : i0 = Zlength arr0) by lia.
    subst i0.
    rewrite Houtput.
    pose proof (pluck_prefix_result_best_spec_tmp arr0 (Zlength arr0)) as Hspec.
    rewrite sublist_self in Hspec by reflexivity.
    apply Hspec. lia. }
  match goal with
  | Hloop : pluck_loop_state input_l i output_l_2 |- _ =>
      pose proof Hloop as Hloop_current
  end.
  Right.
  Exists data_2 output_l_2 2.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.seg data_2 0 2 output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply pluck_loop_state_at_end_spec_tmp with (i0 := i); try assumption; lia.
Qed. 

Lemma proof_of_p068_pluck_return_wit_2 : p068_pluck_return_wit_2.
Proof.
  pre_process.
  assert (pluck_update_best_spec_tmp :
    forall (base : Z) (processed best : list Z) (x : Z),
      pluck_best_spec base processed best ->
      pluck_best_spec base (processed ++ x :: nil)
        (pluck_update x (base + Zlength processed) best)).
  { intros base processed best x Hbest.
    unfold pluck_update.
    destruct (Z.eqb_spec (Z.rem x 2) 0) as [Heven | Hodd].
    - destruct best as [| value best_tail].
      + unfold pluck_best_spec in *.
        exists (length processed).
        repeat split.
        * rewrite Zlength_correct. lia.
        * rewrite nth_error_app2 by lia.
          replace (length processed - length processed)%nat with 0%nat by lia.
          reflexivity.
        * exact Heven.
        * intros y Hy Hy_even.
          apply in_app_or in Hy as [Hy | [Hy | []]].
          -- exfalso. exact (Hbest y Hy Hy_even).
          -- subst y. lia.
        * intros j Hj Hnth_eq.
          assert (Hin_x : In x processed).
          { rewrite app_nth1 in Hnth_eq by lia.
            rewrite <- Hnth_eq.
            apply nth_In. lia. }
          exact (Hbest x Hin_x Heven).
      + destruct best_tail as [| index best_tail]; [contradiction|].
        destruct best_tail as [| extra rest]; [| contradiction].
        unfold pluck_best_spec in Hbest.
        destruct Hbest as [idx [Hindex [Hnth [Hvalue_even [Hmin Hfirst]]]]].
        destruct (Z.ltb_spec x value) as [Hlt | Hnlt].
        * unfold pluck_best_spec.
          exists (length processed).
          repeat split.
          -- rewrite Zlength_correct. lia.
          -- rewrite nth_error_app2 by lia.
             replace (length processed - length processed)%nat with 0%nat by lia.
             reflexivity.
          -- exact Heven.
          -- intros y Hy Hy_even.
             apply in_app_or in Hy as [Hy | [Hy | []]].
             ++ specialize (Hmin y Hy Hy_even). lia.
             ++ subst y. lia.
          -- intros j Hj Hnth_eq.
             assert (Hin_x : In x processed).
             { rewrite app_nth1 in Hnth_eq by lia.
               rewrite <- Hnth_eq.
               apply nth_In. lia. }
             specialize (Hmin x Hin_x Heven). lia.
        * unfold pluck_best_spec.
          exists idx.
          assert (Hidx_len : (idx < length processed)%nat).
          { apply nth_error_Some. rewrite Hnth. discriminate. }
          repeat split.
          -- exact Hindex.
          -- rewrite nth_error_app1 by exact Hidx_len. exact Hnth.
          -- exact Hvalue_even.
          -- intros y Hy Hy_even.
             apply in_app_or in Hy as [Hy | [Hy | []]].
             ++ exact (Hmin y Hy Hy_even).
             ++ subst y. lia.
          -- intros j Hj.
             rewrite app_nth1 by lia.
             exact (Hfirst j Hj).
    - destruct best as [| value best_tail].
      + unfold pluck_best_spec in *.
        intros y Hy.
        apply in_app_or in Hy as [Hy | [Hy | []]].
        * exact (Hbest y Hy).
        * subst y. exact Hodd.
      + destruct best_tail as [| index best_tail]; [contradiction|].
        destruct best_tail as [| extra rest]; [| contradiction].
        unfold pluck_best_spec in Hbest |- *.
        destruct Hbest as [idx [Hindex [Hnth [Hvalue_even [Hmin Hfirst]]]]].
        exists idx.
        assert (Hidx_len : (idx < length processed)%nat).
        { apply nth_error_Some. rewrite Hnth. discriminate. }
        repeat split.
        * exact Hindex.
        * rewrite nth_error_app1 by exact Hidx_len. exact Hnth.
        * exact Hvalue_even.
        * intros y Hy Hy_even.
          apply in_app_or in Hy as [Hy | [Hy | []]].
          -- exact (Hmin y Hy Hy_even).
          -- subst y. contradiction.
        * intros j Hj.
          rewrite app_nth1 by lia.
          exact (Hfirst j Hj). }
  assert (pluck_scan_from_best_spec_tmp :
    forall (rest : list Z) (start base : Z) (processed best : list Z),
      start = base + Zlength processed ->
      pluck_best_spec base processed best ->
      pluck_best_spec base (processed ++ rest)
        (pluck_scan_from start rest best)).
  { induction rest as [| x xs IH]; intros start base processed best Hstart Hbest.
    - simpl. rewrite app_nil_r. exact Hbest.
    - simpl.
      replace (processed ++ x :: xs) with ((processed ++ x :: nil) ++ xs)
        by (rewrite <- app_assoc; reflexivity).
      eapply IH.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      + rewrite Hstart.
        apply pluck_update_best_spec_tmp.
        exact Hbest. }
  assert (pluck_prefix_result_best_spec_tmp :
    forall (arr : list Z) (i0 : Z),
      0 <= i0 <= Zlength arr ->
      pluck_best_spec 0 (sublist 0 i0 arr) (pluck_prefix_result arr i0)).
  { intros arr0 i0 Hi.
    unfold pluck_prefix_result.
    change (sublist 0 i0 arr0) with (@nil Z ++ sublist 0 i0 arr0) at 1.
    eapply pluck_scan_from_best_spec_tmp.
    - rewrite Zlength_nil. lia.
    - unfold pluck_best_spec.
      intros y Hy. contradiction. }
  assert (pluck_loop_state_at_end_spec_tmp :
    forall (arr output : list Z) (i0 : Z),
      list_nonnegative arr ->
      i0 >= Zlength arr ->
      pluck_loop_state arr i0 output ->
      problem_68_spec arr output).
  { intros arr0 output i0 Hnonneg Hend Hloop.
    unfold problem_68_spec.
    split; [exact Hnonneg|].
    destruct Hloop as [Hrange Houtput].
    assert (Hi : i0 = Zlength arr0) by lia.
    subst i0.
    rewrite Houtput.
    pose proof (pluck_prefix_result_best_spec_tmp arr0 (Zlength arr0)) as Hspec.
    rewrite sublist_self in Hspec by reflexivity.
    apply Hspec. lia. }
  match goal with
  | Hloop : pluck_loop_state input_l i nil |- _ =>
      pose proof Hloop as Hloop_current
  end.
  Left.
  Exists data_2 (@nil Z) 0.
  rewrite (IntArray.seg_empty data_2 0 0).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel (IntArray.undef_seg data_2 0 2).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_nil. reflexivity.
    + apply pluck_loop_state_at_end_spec_tmp with (i0 := i); try assumption; lia.
Qed. 
