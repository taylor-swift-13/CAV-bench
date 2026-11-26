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
From SimpleC.EE.CAV.verify_20260626_04020025942_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold list_not_contains.
    change (sublist 0 0 l) with (@nil Z).
    simpl; tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold list_not_contains in *.
    replace (i - 0) with i in H by lia.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    intro Hin.
    apply in_app_or in Hin.
    destruct Hin as [Hin | [Hin | Hin]]; try contradiction.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold list_not_contains in *.
    assert (Hsub : sublist 0 i l = l).
    {
      replace i with (Zlength l) by lia.
      unfold sublist.
      rewrite Zlength_correct, Nat2Z.id.
      simpl.
      rewrite firstn_all.
      reflexivity.
    }
    rewrite <- Hsub.
    assumption.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold list_contains.
    replace (i - 0) with i in H by lia.
    rewrite <- H.
    unfold Znth.
    apply nth_In.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l1_size_pre).
  sep_apply_l_atomic (IntArray.full_to_seg l2_pre l2_size_pre input_l2).
  change (common_values (sublist 0 0 input_l1) input_l2) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l1_size_pre).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold common_values.
      change (sublist 0 0 input_l1) with (@nil Z).
      simpl.
      rewrite Zlength_nil.
      reflexivity.
    + unfold common_first_loop, common_values.
      change (sublist 0 0 input_l1) with (@nil Z).
      simpl.
      split; [lia | reflexivity].
Qed.

Lemma proof_of_p058_common_entail_wit_5_1 : p058_common_entail_wit_5_1.
Proof.
  pre_process.
  unfold list_contains, list_not_contains in *.
  assert (Hcommon_snoc :
    forall seen rest l2 x,
      common_values_aux seen (rest ++ x :: nil) l2 =
      (let seen' := common_values_aux seen rest l2 in
       if in_dec Z.eq_dec x seen' then seen'
       else if in_dec Z.eq_dec x l2 then seen' ++ x :: nil else seen')).
  {
    intros seen rest.
    revert seen.
    induction rest as [| y rest IH]; intros seen l2 x; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec y seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec y l2); apply IH.
  }
  assert (Hsub_next :
    sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ current :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    match goal with
    | Hcur : current = Znth i input_l1 0 |- _ => rewrite <- Hcur
    end.
    reflexivity.
  }
  assert (Hnext :
    common_values (sublist 0 (i + 1) input_l1) input_l2 =
    common_values (sublist 0 i input_l1) input_l2 ++ current :: nil).
  {
    unfold common_values.
    rewrite Hsub_next.
    rewrite Hcommon_snoc.
    change (common_values_aux nil (sublist 0 i input_l1) input_l2)
      with (common_values (sublist 0 i input_l1) input_l2).
    destruct (in_dec Z.eq_dec current
      (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
    - match goal with
      | Hnin : ~ In current (common_values (sublist 0 i input_l1) input_l2) |- _ =>
          contradiction
      end.
    - destruct (in_dec Z.eq_dec current input_l2) as [Hin_l2 | Hnot_l2].
      + simpl.
        destruct (in_dec Z.eq_dec current
          (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen' | Hnot_seen'];
          [contradiction | reflexivity].
      + match goal with
        | Hin : In current input_l2 |- _ => contradiction
        end.
  }
  rewrite Hnext.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1)
      (common_values (sublist 0 i input_l1) input_l2 ++ current :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l1_size_pre).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + unfold common_first_loop.
      split; [lia | symmetry; exact Hnext].
Qed.

Lemma proof_of_p058_common_entail_wit_5_2 : p058_common_entail_wit_5_2.
Proof.
  pre_process.
  unfold list_contains, list_not_contains in *.
  assert (Hcommon_snoc :
    forall seen rest l2 x,
      common_values_aux seen (rest ++ x :: nil) l2 =
      (let seen' := common_values_aux seen rest l2 in
       if in_dec Z.eq_dec x seen' then seen'
       else if in_dec Z.eq_dec x l2 then seen' ++ x :: nil else seen')).
  {
    intros seen rest.
    revert seen.
    induction rest as [| y rest IH]; intros seen l2 x; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec y seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec y l2); apply IH.
  }
  assert (Hsub_next :
    sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ current :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    match goal with
    | Hcur : current = Znth i input_l1 0 |- _ => rewrite <- Hcur
    end.
    reflexivity.
  }
  assert (Hnext :
    common_values (sublist 0 (i + 1) input_l1) input_l2 =
    common_values (sublist 0 i input_l1) input_l2).
  {
    unfold common_values.
    rewrite Hsub_next.
    rewrite Hcommon_snoc.
    change (common_values_aux nil (sublist 0 i input_l1) input_l2)
      with (common_values (sublist 0 i input_l1) input_l2).
    destruct (in_dec Z.eq_dec current
      (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
    - match goal with
      | Hnin : ~ In current (common_values (sublist 0 i input_l1) input_l2) |- _ =>
          contradiction
      end.
    - destruct (in_dec Z.eq_dec current input_l2) as [Hin_l2 | Hnot_l2].
      + match goal with
        | Hnin : ~ In current input_l2 |- _ => contradiction
        end.
      + simpl.
        destruct (in_dec Z.eq_dec current
          (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen' | Hnot_seen'];
          [contradiction | reflexivity].
  }
  rewrite Hnext.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size
      (common_values (sublist 0 i input_l1) input_l2)).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold common_first_loop.
    split; [lia | symmetry; exact Hnext].
Qed.

Lemma proof_of_p058_common_entail_wit_5_3 : p058_common_entail_wit_5_3.
Proof.
  pre_process.
  unfold list_contains, list_not_contains in *.
  assert (Hcommon_snoc :
    forall seen rest l2 x,
      common_values_aux seen (rest ++ x :: nil) l2 =
      (let seen' := common_values_aux seen rest l2 in
       if in_dec Z.eq_dec x seen' then seen'
       else if in_dec Z.eq_dec x l2 then seen' ++ x :: nil else seen')).
  {
    intros seen rest.
    revert seen.
    induction rest as [| y rest IH]; intros seen l2 x; simpl.
    - reflexivity.
    - destruct (in_dec Z.eq_dec y seen).
      + apply IH.
      + destruct (in_dec Z.eq_dec y l2); apply IH.
  }
  assert (Hsub_next :
    sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ current :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i input_l1) by lia.
    rewrite (sublist_single 0 i input_l1) by lia.
    match goal with
    | Hcur : current = Znth i input_l1 0 |- _ => rewrite <- Hcur
    end.
    reflexivity.
  }
  assert (Hnext :
    common_values (sublist 0 (i + 1) input_l1) input_l2 =
    common_values (sublist 0 i input_l1) input_l2).
  {
    unfold common_values.
    rewrite Hsub_next.
    rewrite Hcommon_snoc.
    change (common_values_aux nil (sublist 0 i input_l1) input_l2)
      with (common_values (sublist 0 i input_l1) input_l2).
    destruct (in_dec Z.eq_dec current
      (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen | Hnot_seen].
    - simpl.
      destruct (in_dec Z.eq_dec current
        (common_values (sublist 0 i input_l1) input_l2)) as [Hin_seen' | Hnot_seen'];
        [reflexivity | contradiction].
    - match goal with
      | Hin : In current (common_values (sublist 0 i input_l1) input_l2) |- _ =>
          contradiction
      end.
  }
  rewrite Hnext.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size
      (common_values (sublist 0 i input_l1) input_l2)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold common_first_loop.
    split; [lia | symmetry; exact Hnext].
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  unfold list_contains, list_not_contains in *.
  assert (Hcommon_in :
    forall seen rest l2 x,
      In x (common_values_aux seen rest l2) <->
      In x seen \/ (In x rest /\ In x l2)).
  {
    intros seen rest.
    revert seen.
    induction rest as [| y rest IH]; intros seen l2 x; simpl.
    - split; intro Hin.
      + left; assumption.
      + destruct Hin as [Hin | [Hin _]]; [assumption | contradiction].
    - destruct (in_dec Z.eq_dec y seen) as [Hy_seen | Hy_not_seen].
      + rewrite IH.
        split.
        * intros [Hx_seen | [Hx_rest Hx_l2]].
          -- left; exact Hx_seen.
          -- right; split; [right; exact Hx_rest | exact Hx_l2].
        * intros [Hx_seen | [[Hx_y | Hx_rest] Hx_l2]].
          -- left; exact Hx_seen.
          -- subst; left; exact Hy_seen.
          -- right; split; [exact Hx_rest | exact Hx_l2].
      + destruct (in_dec Z.eq_dec y l2) as [Hy_l2 | Hy_not_l2].
        * rewrite IH.
          rewrite in_app_iff.
          simpl.
          split.
          -- intros [[Hx_seen | [Hx_y | Hfalse]] | [Hx_rest Hx_l2]].
             ++ left; exact Hx_seen.
             ++ subst; right; split; [left; reflexivity | exact Hy_l2].
             ++ contradiction.
             ++ right; split; [right; exact Hx_rest | exact Hx_l2].
          -- intros [Hx_seen | [[Hx_y | Hx_rest] Hx_l2]].
             ++ left; left; exact Hx_seen.
             ++ subst; left; right; left; reflexivity.
             ++ right; split; [exact Hx_rest | exact Hx_l2].
        * rewrite IH.
          split.
          -- intros [Hx_seen | [Hx_rest Hx_l2]].
             ++ left; exact Hx_seen.
             ++ right; split; [right; exact Hx_rest | exact Hx_l2].
          -- intros [Hx_seen | [[Hx_y | Hx_rest] Hx_l2]].
             ++ left; exact Hx_seen.
             ++ subst; contradiction.
             ++ right; split; [exact Hx_rest | exact Hx_l2].
  }
  assert (Hcommon_nodup :
    forall seen rest l2,
      NoDup seen -> NoDup (common_values_aux seen rest l2)).
  {
    intros seen rest.
    revert seen.
    induction rest as [| y rest IH]; intros seen l2 Hnd; simpl.
    - assumption.
    - destruct (in_dec Z.eq_dec y seen) as [Hy_seen | Hy_not_seen].
      + apply IH; assumption.
      + destruct (in_dec Z.eq_dec y l2) as [Hy_l2 | Hy_not_l2].
        * apply IH.
          apply NoDup_app; auto.
          -- constructor; [intro Hin; contradiction | constructor].
          -- intros z Hzseen Hzin.
             simpl in Hzin.
             destruct Hzin as [Hz | Hz]; [subst; contradiction | contradiction].
        * apply IH; assumption.
  }
  assert (Hprefix_full : sublist 0 i input_l1 = input_l1).
  {
    replace i with (Zlength input_l1) by lia.
    unfold sublist.
    rewrite Zlength_correct, Nat2Z.id.
    simpl.
    rewrite firstn_all.
    reflexivity.
  }
  assert (Hperm_full : Permutation (common_values input_l1 input_l2) sorted_l).
  {
    rewrite <- Hprefix_full.
    assumption.
  }
  assert (Hspec : problem_58_spec input_l1 input_l2 sorted_l).
  {
    unfold problem_58_spec.
    split.
    - intro x.
      split; intro Hin.
      + apply (Permutation_in x (Permutation_sym Hperm_full)) in Hin.
        unfold common_values in Hin.
        apply Hcommon_in in Hin.
        destruct Hin as [Hin | Hin]; [contradiction | exact Hin].
      + apply (Permutation_in x Hperm_full).
        unfold common_values.
        apply Hcommon_in.
        right; exact Hin.
    - split.
      + match goal with
        | Hsorted : sorted_int_list_by 1 sorted_l |- _ =>
            unfold sorted_int_list_by in Hsorted; simpl in Hsorted; exact Hsorted
        end.
      + eapply Permutation_NoDup.
        * exact Hperm_full.
        * unfold common_values.
          apply Hcommon_nodup.
          constructor.
  }
  Exists sorted_full_l sorted_l output_size_2 data_2.
  sep_apply_l_atomic (IntArray.seg_to_full l2_pre 0 l2_size_pre input_l2).
  replace (l2_pre + 0 * sizeof(INT)) with l2_pre by lia.
  replace (l2_size_pre - 0) with l2_size_pre by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
    cancel (IntArray.full data_2 l1_size_pre sorted_full_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.
