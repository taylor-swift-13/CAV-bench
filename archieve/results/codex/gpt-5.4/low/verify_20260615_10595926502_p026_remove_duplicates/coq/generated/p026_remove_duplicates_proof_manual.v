Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_10595926502_p026_remove_duplicates Require Import p026_remove_duplicates_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p026_remove_duplicates.

Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string_scope.
Local Open Scope list.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  Exists l.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. unfold list_not_contains. simpl. tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  assert (Hlt0 : i < Zlength l) by (rewrite <- H5; exact H0).
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- H1; exact Hlt0).
  destruct l2_2 as [| a l2'].
  - rewrite app_nil_r in H1. rewrite H1 in H5. rewrite <- H2 in H5. lia.
  - Exists (l1_2 ++ a :: nil).
    Exists l2'.
    split_pure_spatial.
    + cancel (IntArray.seg a_pre 0 n_pre l).
    + split_pures.
      * dump_pre_spatial. subst. rewrite <- app_assoc. reflexivity.
      * dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. exact H5.
      * dump_pre_spatial.
        unfold list_not_contains in *.
        intros Hin.
        apply in_app_or in Hin.
        destruct Hin as [Hin | Hin].
        -- contradiction.
        -- simpl in Hin. destruct Hin as [Hx | Hin].
           ++ subst a.
              assert (Hzi : Znth (i - 0) l 0 = x_pre).
              { rewrite H1. replace (i - 0) with i by lia.
                rewrite app_Znth2 by lia.
                replace (i - Zlength l1_2) with 0 by lia.
                reflexivity. }
              rewrite Hzi in H. contradiction.
            ++ contradiction.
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
      assert (i = n_pre) by lia.
      assert (Hl2 : Zlength l2 = 0).
      { rewrite H0 in H4.
        rewrite Zlength_app in H4.
        rewrite <- H1 in H4.
        lia. }
      apply Zlength_nil_inv in Hl2.
      subst l2.
      rewrite app_nil_r in H0.
      subst l.
      exact H5.
    + dump_pre_spatial. exact H4.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold list_contains.
      rewrite H1 in H.
      subst l.
      destruct l2 as [| a l2'].
      * rewrite app_nil_r in H5. rewrite <- H2 in H5. lia.
      * apply in_or_app.
        right.
        simpl.
        left.
        assert (Hza : Znth (i - 0) (l1 ++ a :: l2') 0 = a).
        { replace (i - 0) with i by lia.
          rewrite app_Znth2 by lia.
          replace (i - Zlength l1) with 0 by lia.
          reflexivity. }
        rewrite Hza in H.
        subst a.
        reflexivity.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p026_remove_duplicates_entail_wit_1 : p026_remove_duplicates_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  Exists nil.
  split_pure_spatial.
  - cancel (IntArray.full numbers_pre numbers_size_pre input_l).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_full retval_2 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_4 numbers_size_pre).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 numbers_size_pre).
    cancel (IntArray.undef_seg retval_3 0 numbers_size_pre).
    cancel (IntArray.undef_seg retval_4 0 numbers_size_pre).
    sep_apply_r_atomic (proj2 (IntArray.seg_empty retval_3 0 0)).
    + split_pure_spatial.
      * cancel emp.
      * dump_pre_spatial. lia.
    + sep_apply_r_atomic (proj2 (IntArray.seg_empty retval_4 0 0)).
      * split_pure_spatial.
        -- cancel emp.
        -- dump_pre_spatial. lia.
      * cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial.
      unfold remove_duplicates_first_loop, seen_values.
      simpl.
      split; [lia |].
      split; reflexivity.
Qed.
