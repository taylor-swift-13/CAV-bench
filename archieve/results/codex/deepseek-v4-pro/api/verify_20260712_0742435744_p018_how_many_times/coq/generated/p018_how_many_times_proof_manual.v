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
From SimpleC.EE.CAV.verify_20260712_0742435744_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_35 : p018_how_many_times_safety_wit_35.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_1 : p018_how_many_times_entail_wit_1.
Proof.
  pre_process.
  assert (retval_2 = m) by (dump_pre_spatial; exact H4).
  assert (retval = n) by (dump_pre_spatial; exact H14).
  subst retval_2 retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_1 : p018_how_many_times_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_2 : p018_how_many_times_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_3 : p018_how_many_times_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_2_4 : p018_how_many_times_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_1 : p018_how_many_times_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_2 : p018_how_many_times_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_3 : p018_how_many_times_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_3_4 : p018_how_many_times_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + unfold match_progress. split; intros; try discriminate.
      unfold match_prefix. intros. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_1 : p018_how_many_times_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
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
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial. exact H18.
    + dump_pre_spatial. exact H19.
    + dump_pre_spatial. exact H20.
    + dump_pre_spatial. exact H21.
    + dump_pre_spatial. exact H22.
    + dump_pre_spatial. exact H23.
    + dump_pre_spatial. exact H24.
    + dump_pre_spatial. exact H25.
    + dump_pre_spatial. exact H26.
    + dump_pre_spatial. exact H27.
    + dump_pre_spatial. exact H28.
    + dump_pre_spatial. exact H29.
    + dump_pre_spatial. exact H30.
    + dump_pre_spatial. exact H31.
    + dump_pre_spatial. exact H32.
    + dump_pre_spatial. exact H33.
    + dump_pre_spatial. exact H34.
Qed.

Lemma proof_of_p018_how_many_times_entail_wit_4_2 : p018_how_many_times_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str (n0 + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring (m0 + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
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
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. exact H17.
    + dump_pre_spatial. exact H18.
    + dump_pre_spatial. exact H19.
    + dump_pre_spatial. exact H20.
    + dump_pre_spatial. exact H21.
    + dump_pre_spatial. exact H22.
    + dump_pre_spatial. exact H23.
    + dump_pre_spatial. exact H24.
    + dump_pre_spatial. exact H25.
    + dump_pre_spatial. exact H26.
    + dump_pre_spatial. exact H27.
    + dump_pre_spatial. exact H28.
    + dump_pre_spatial. exact H29.
    + dump_pre_spatial. exact H30.
    + dump_pre_spatial. exact H31.
    + dump_pre_spatial. exact H32.
    + dump_pre_spatial. exact H33.
    + dump_pre_spatial. exact H34.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_1 : p018_how_many_times_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      unfold problem_18_spec.
      assert (i = n0 - m0 + 1) by lia.
      subst i.
      rewrite (count_matches_upto_Zlength l sub n0 m0).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_2 : p018_how_many_times_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      unfold problem_18_spec.
      assert (i = n0 - m0 + 1) by lia.
      subst i.
      rewrite (count_matches_upto_Zlength l sub n0 m0).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_3 : p018_how_many_times_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      unfold problem_18_spec.
      assert (i = n0 - m0 + 1) by lia.
      subst i.
      rewrite (count_matches_upto_Zlength l sub n0 m0).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_4 : p018_how_many_times_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      unfold problem_18_spec.
      assert (i = n0 - m0 + 1) by lia.
      subst i.
      rewrite (count_matches_upto_Zlength l sub n0 m0).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_5 : p018_how_many_times_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + unfold problem_18_spec.
      assert (retval_2 = m) by (dump_pre_spatial; exact H4).
      assert (retval = n) by (dump_pre_spatial; exact H12).
      assert (m > n) by lia.
      subst retval_2 retval.
      rewrite (count_matches_upto_empty l sub n m).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_6 : p018_how_many_times_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + unfold problem_18_spec.
      assert (retval_2 = m) by (dump_pre_spatial; exact H3).
      assert (m = 0) by (dump_pre_spatial; exact H).
      subst retval_2 m.
      rewrite (count_matches_upto_zero_sub l).
      reflexivity.
Qed.

Lemma proof_of_p018_how_many_times_return_wit_7 : p018_how_many_times_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full substring_pre (m + 1) (app sub (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + unfold problem_18_spec.
      assert (retval = n) by (dump_pre_spatial; exact H11).
      assert (n = 0) by (dump_pre_spatial; exact H).
      subst retval n.
      rewrite (count_matches_upto_zero_input l sub).
      reflexivity.
Qed.
