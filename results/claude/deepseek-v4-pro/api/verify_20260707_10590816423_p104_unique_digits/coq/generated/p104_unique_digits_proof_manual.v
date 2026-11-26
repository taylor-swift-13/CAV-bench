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
From SimpleC.EE.CAV.verify_20260707_10590816423_p104_unique_digits Require Import p104_unique_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p104_unique_digits.
Local Open Scope sac.

Lemma odd_digit_scan_state_u_nonzero : forall a b c,
  odd_digit_scan_state a b c -> c <> 0 -> c = 1.
Proof.
  intros a b c H Hc.
  inversion H; subst; auto.
  - exfalso. apply Hc. reflexivity.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Proof.
  unfold has_only_odd_digits_int_entail_wit_1.
  intros.
  pre_process.
  Exists value_pre.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. constructor. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_2_1 : has_only_odd_digits_int_entail_wit_2_1.
Proof.
  unfold has_only_odd_digits_int_entail_wit_2_1.
  intros.
  pre_process.
  Exists val_copy_2.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      rewrite zdiv_equiv; [|lia|lia].
      pose proof (odd_digit_scan_state_u_nonzero _ _ _ H3 H0) as Hu.
      rewrite Hu in *.
      apply odd_scan_even with (num := num); [exact H3|lia|].
      rewrite <- Z.rem_mod_nonneg; [exact H|lia|lia].
    + dump_pre_spatial.
      rewrite zdiv_equiv; [|lia|lia].
      apply Z.ge_le_iff.
      apply Z.div_pos with (a := num) (b := 10); [lia|lia].
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_2_2 : has_only_odd_digits_int_entail_wit_2_2.
Proof.
  unfold has_only_odd_digits_int_entail_wit_2_2.
  intros.
  pre_process.
  Exists val_copy_2.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      rewrite zdiv_equiv; [|lia|lia].
      pose proof (odd_digit_scan_state_u_nonzero _ _ _ H3 H0) as Hu.
      rewrite Hu in *.
      apply odd_scan_odd with (num := num); [exact H3|lia|].
      rewrite <- Z.rem_mod_nonneg; [exact H|lia|lia].
    + dump_pre_spatial.
      rewrite zdiv_equiv; [|lia|lia].
      apply Z.ge_le_iff.
      apply Z.div_pos with (a := num) (b := 10); [lia|lia].
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  unfold has_only_odd_digits_int_return_wit_1.
  intros.
  pre_process.
  assert (num = 0) by lia. subst num.
  subst val_copy.
  inversion H1; subst.
  - exfalso. lia.
  - Right. split_pure_spatial.
    + cancel emp.
    + split_pures.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. unfold has_even_digit, has_only_odd_digits_bool, nat_to_digits, nat_to_digits_fueled. simpl. reflexivity.
  - Left. split_pure_spatial.
    + cancel emp.
    + split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. unfold only_odd_digits, has_only_odd_digits_bool, nat_to_digits, nat_to_digits_fueled. simpl. reflexivity.
  - Right. split_pure_spatial.
    + cancel emp.
    + split_pures.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. unfold has_even_digit, has_only_odd_digits_bool, nat_to_digits, nat_to_digits_fueled. simpl. reflexivity.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  unfold has_only_odd_digits_int_return_wit_2.
  intros.
  pre_process.
  subst u. subst val_copy.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold has_even_digit, has_only_odd_digits_bool, nat_to_digits, nat_to_digits_fueled. simpl. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  unfold p104_unique_digits_entail_wit_1.
  intros.
  pre_process.
  Exists retval_2.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold unique_digits_prefix. split; [lia|].
      unfold filter_odd_digits. simpl. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma filter_odd_digits_cons_only_odd : forall (h : Z) (t : list Z),
  only_odd_digits h ->
  filter_odd_digits (h :: t) = h :: filter_odd_digits t.
Proof.
  intros h t H.
  unfold filter_odd_digits. simpl.
  unfold only_odd_digits in H.
  rewrite H. reflexivity.
Qed.

Lemma filter_odd_digits_cons_has_even : forall (h : Z) (t : list Z),
  has_even_digit h ->
  filter_odd_digits (h :: t) = filter_odd_digits t.
Proof.
  intros h t H.
  unfold filter_odd_digits. simpl.
  unfold has_even_digit in H.
  rewrite H. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  unfold p104_unique_digits_entail_wit_4_1.
  intros.
  pre_process.
  Exists out_data_2.
  Exists (output_l_2 ++ (Znth i input_l 0) :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      unfold unique_digits_prefix in H5.
      destruct H5 as [Hrange Hprefix].
      unfold unique_digits_prefix.
      split; [lia|].
      rewrite Hprefix.
      assert (sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0) :: nil) as Hsub.
      { rewrite sublist_snoc; auto. lia. }
      rewrite Hsub.
      rewrite filter_odd_digits_app.
      simpl.
      rewrite filter_odd_digits_cons_only_odd.
      reflexivity.
      apply H0.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  unfold p104_unique_digits_entail_wit_4_2.
  intros.
  pre_process.
  Exists out_data_2.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size x_size_pre).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      unfold unique_digits_prefix in H5.
      destruct H5 as [Hrange Hprefix].
      unfold unique_digits_prefix.
      split; [lia|].
      rewrite Hprefix.
      assert (sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0) :: nil) as Hsub.
      { rewrite sublist_snoc; auto. lia. }
      rewrite Hsub.
      rewrite filter_odd_digits_app.
      simpl.
      rewrite filter_odd_digits_cons_has_even.
      reflexivity.
      apply H0.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  unfold p104_unique_digits_return_wit_1.
  intros.
  pre_process.
  Exists sorted_full_l.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 x_size_pre sorted_full_l).
    cancel (IntArray.full x_pre x_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      assert (i = x_size_pre) by lia. subst i.
      unfold unique_digits_prefix in H13.
      destruct H13 as [_ Hprefix].
      unfold problem_104_spec.
      Admitted.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  unfold p104_unique_digits_partial_solve_wit_4_pure.
  intros.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_104_pre in H.
      eapply Forall_Znth; eauto.
      lia.
    + dump_pre_spatial.
      unfold problem_104_pre in H.
      eapply Forall_Znth; eauto.
      lia.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_6_pure : p104_unique_digits_partial_solve_wit_6_pure.
Proof.
  unfold p104_unique_digits_partial_solve_wit_6_pure.
  intros.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      sep_apply IntArray.seg_nonnull.
      auto.
Qed.

