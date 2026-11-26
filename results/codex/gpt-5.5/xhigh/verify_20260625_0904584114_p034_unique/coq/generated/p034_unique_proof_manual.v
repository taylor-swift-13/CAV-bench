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
From SimpleC.EE.CAV.verify_20260625_0904584114_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_not_contains.
    rewrite Zsublist_nil; [ simpl; tauto | lia ].
Qed. 

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_not_contains in *.
    replace (i - 0) with i in * by lia.
    intro Hin.
    rewrite (sublist_split 0 (i + 1) i l) in Hin by lia.
    rewrite (sublist_single 0 i l) in Hin by lia.
    apply in_app_or in Hin.
    destruct Hin as [Hin | [Hin | []]].
    + match goal with H : ~ In x_pre (sublist 0 i l) |- _ => apply H; exact Hin end.
    + subst; contradiction.
Qed. 

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_not_contains in *.
    replace i with n_pre in * by lia.
    match goal with
    | Hlen : n_pre = Zlength l,
      Hnot : ~ In x_pre (sublist 0 n_pre l) |- ~ In x_pre l =>
        rewrite Hlen in Hnot;
        rewrite sublist_self in Hnot by reflexivity;
        exact Hnot
    end.
Qed. 

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia.
    unfold list_contains.
    replace (i - 0) with i in * by lia.
    rewrite <- H.
    unfold Znth.
    apply nth_In.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- (@Zlength_correct Z l).
    lia.
Qed. 

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    rewrite (IntArray.seg_empty retval_2 0 0).
    entailer!.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_nil; lia.
    + unfold unique_first_loop, seen_values.
      split; [ lia | ].
      rewrite Zsublist_nil by lia.
      reflexivity.
Qed. 

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (Znth i input_l 0) :: nil).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ (Znth i input_l 0) :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + assert (seen_values_app_single : forall xs x,
          seen_values (xs ++ x :: nil) =
          if in_dec Z.eq_dec x (seen_values xs)
          then seen_values xs
          else seen_values xs ++ x :: nil).
      { assert (seen_values_aux_app : forall seen xs ys,
            seen_values_aux seen (xs ++ ys) =
            seen_values_aux (seen_values_aux seen xs) ys).
        { intros seen xs; revert seen; induction xs as [| a xs IH]; intros seen ys; simpl.
          - reflexivity.
          - destruct (in_dec Z.eq_dec a seen); apply IH. }
        intros xs x.
        unfold seen_values.
        rewrite seen_values_aux_app.
        simpl.
        reflexivity. }
      match goal with
      | Hloop : unique_first_loop input_l i output_l_2,
        Hnot : list_not_contains (Znth i input_l 0) output_l_2 |- _ =>
          unfold unique_first_loop in *;
          destruct Hloop as [Hrange Hseen];
          split; [ lia | ];
          rewrite (sublist_split 0 (i + 1) i input_l) by lia;
          rewrite (sublist_single 0 i input_l) by lia;
          rewrite seen_values_app_single;
          destruct (in_dec Z.eq_dec (Znth i input_l 0)
                    (seen_values (sublist 0 i input_l))) as [Hin | Hnin];
          [ exfalso; unfold list_not_contains in Hnot; rewrite <- Hseen in Hin; apply Hnot; exact Hin
          | rewrite <- Hseen; reflexivity ]
      end.
Qed. 

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (seen_values_app_single : forall xs x,
          seen_values (xs ++ x :: nil) =
          if in_dec Z.eq_dec x (seen_values xs)
          then seen_values xs
          else seen_values xs ++ x :: nil).
    { assert (seen_values_aux_app : forall seen xs ys,
          seen_values_aux seen (xs ++ ys) =
          seen_values_aux (seen_values_aux seen xs) ys).
      { intros seen xs; revert seen; induction xs as [| a xs IH]; intros seen ys; simpl.
        - reflexivity.
        - destruct (in_dec Z.eq_dec a seen); apply IH. }
      intros xs x.
      unfold seen_values.
      rewrite seen_values_aux_app.
      simpl.
      reflexivity. }
    match goal with
    | Hloop : unique_first_loop input_l i output_l_2,
      Hinout : list_contains (Znth i input_l 0) output_l_2 |- _ =>
        unfold unique_first_loop in *;
        destruct Hloop as [Hrange Hseen];
        split; [ lia | ];
        rewrite (sublist_split 0 (i + 1) i input_l) by lia;
        rewrite (sublist_single 0 i input_l) by lia;
        rewrite seen_values_app_single;
        destruct (in_dec Z.eq_dec (Znth i input_l 0)
                  (seen_values (sublist 0 i input_l))) as [Hin | Hnin];
        [ exact Hseen
        | exfalso; unfold list_contains in Hinout; rewrite Hseen in Hinout; apply Hnin; exact Hinout ]
    end.
Qed. 

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel (IntArray.full data_2 l_size_pre sorted_full_l).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (seen_values_In_iff : forall xs z,
        In z (seen_values xs) <-> In z xs).
    { assert (Haux : forall acc rest z,
          In z (seen_values_aux acc rest) <-> In z acc \/ In z rest).
      { intros acc rest. revert acc.
        induction rest as [| x rest IH]; intros acc z; simpl.
        - split; intro Hin.
          + left; exact Hin.
          + destruct Hin as [Hin | []]; exact Hin.
        - destruct (in_dec Z.eq_dec x acc) as [Hin | Hnin].
          + rewrite IH. simpl.
            split; intro Hz.
            * destruct Hz as [Hz | Hz].
              -- left; exact Hz.
              -- right; right; exact Hz.
            * destruct Hz as [Hz | [Hz | Hz]].
              -- left; exact Hz.
              -- subst z; left; exact Hin.
              -- right; exact Hz.
          + rewrite IH. rewrite in_app_iff. simpl.
            split; intro Hz.
            * destruct Hz as [[Hz | [Hz | []]] | Hz].
              -- left; exact Hz.
              -- right; left; exact Hz.
              -- right; right; exact Hz.
            * destruct Hz as [Hz | [Hz | Hz]].
              -- left; left; exact Hz.
              -- left; right; left; exact Hz.
              -- right; exact Hz. }
      intros xs z.
      unfold seen_values.
      rewrite Haux.
      simpl.
      tauto. }
    assert (seen_values_NoDup : forall xs, NoDup (seen_values xs)).
    { unfold seen_values.
      assert (Haux : forall acc rest,
          NoDup acc -> NoDup (seen_values_aux acc rest)).
      { intros acc rest. revert acc.
        induction rest as [| x rest IH]; intros acc Hnd; simpl.
        - exact Hnd.
        - destruct (in_dec Z.eq_dec x acc) as [Hin | Hnin].
          + apply IH. exact Hnd.
          + apply IH.
            apply NoDup_app.
            * exact Hnd.
            * constructor; [intro Hin; destruct Hin | constructor].
            * intros y Hy Hyin.
              simpl in Hyin.
              destruct Hyin as [Hyin | []].
              subst; contradiction. }
      intros xs.
      apply Haux.
      constructor. }
    unfold problem_34_spec.
    match goal with
    | Hsorted : sorted_int_list_by 1 sorted_l,
      Hperm : Permutation output_l_2 sorted_l,
      Hloop : unique_first_loop input_l i output_l_2 |- _ =>
        assert (Hout_seen : output_l_2 = seen_values input_l);
        [ unfold unique_first_loop in Hloop;
          destruct Hloop as [Hrange Hseen];
          rewrite Hseen;
          replace i with (Zlength input_l) by lia;
          rewrite sublist_self by reflexivity;
          reflexivity
        | split;
          [ unfold sorted_int_list_by in Hsorted; simpl in Hsorted; exact Hsorted
          | split;
            [ eapply Permutation_NoDup;
              [ exact Hperm
              | rewrite Hout_seen; apply seen_values_NoDup ]
            | intro z; split; intro Hin;
              [ eapply (Permutation_in z);
                [ exact Hperm
                | rewrite Hout_seen; rewrite seen_values_In_iff; exact Hin ]
              | rewrite <- seen_values_In_iff;
                rewrite <- Hout_seen;
                eapply (Permutation_in z);
                [ apply Permutation_sym; exact Hperm
                | exact Hin ] ] ] ] ]
    end.
Qed. 
