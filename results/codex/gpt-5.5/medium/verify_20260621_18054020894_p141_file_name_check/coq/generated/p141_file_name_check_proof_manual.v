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
From SimpleC.EE.CAV.verify_20260621_18054020894_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p141_file_name_check.
Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_dll.
    right; right. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_dll.
    right; right. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_txt.
    left. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_txt.
    left. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_exe.
    right; left. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process.
  subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!.
  - unfold suffix_ok, suffix_exe.
    right; left. replace (Zlength l) with len by lia. repeat split; assumption.
  - unfold is_alpha. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcount_app: forall f a b,
             count_by_zb f (a ++ b) = count_by_zb f a + count_by_zb f b).
  {
    intros f a; induction a as [| x xs IH]; intros b; simpl; [lia |].
    rewrite IH. destruct (f x); lia.
  }
  try rewrite (app_Znth1 0 l (0 :: nil) i) in * by lia.
  entailer!.
  - unfold dot_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl. unfold is_dot_zb. rewrite H. simpl.
    change (count_by_zb (fun x : Z => (x =? 46)%Z) (sublist 0 i l))
      with (dot_count_upto i l).
    lia.
  - unfold digit_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_digit_zb (Znth i l 0)) with false by
      (unfold is_digit_zb; symmetry; apply Bool.andb_false_intro1; apply Z.leb_gt; lia).
    simpl.
    change (count_by_zb is_digit_zb (sublist 0 i l)) with (digit_count_upto i l).
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hcount_app: forall f a b,
             count_by_zb f (a ++ b) = count_by_zb f a + count_by_zb f b).
  {
    intros f a; induction a as [| x xs IH]; intros b; simpl; [lia |].
    rewrite IH. destruct (f x); lia.
  }
  try rewrite (app_Znth1 0 l (0 :: nil) i) in * by lia.
  entailer!.
  - unfold dot_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_dot_zb (Znth i l 0)) with false by
      (unfold is_dot_zb; symmetry; apply Z.eqb_neq; lia).
    simpl.
    change (count_by_zb is_dot_zb (sublist 0 i l)) with (dot_count_upto i l).
    lia.
  - unfold digit_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_digit_zb (Znth i l 0)) with false by
      (unfold is_digit_zb; symmetry; apply Bool.andb_false_intro2; apply Z.leb_gt; lia).
    simpl.
    change (count_by_zb is_digit_zb (sublist 0 i l)) with (digit_count_upto i l).
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hcount_app: forall f a b,
             count_by_zb f (a ++ b) = count_by_zb f a + count_by_zb f b).
  {
    intros f a; induction a as [| x xs IH]; intros b; simpl; [lia |].
    rewrite IH. destruct (f x); lia.
  }
  try rewrite (app_Znth1 0 l (0 :: nil) i) in * by lia.
  entailer!.
  - unfold dot_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_dot_zb (Znth i l 0)) with false by
      (unfold is_dot_zb; symmetry; apply Z.eqb_neq; lia).
    simpl.
    change (count_by_zb is_dot_zb (sublist 0 i l)) with (dot_count_upto i l).
    lia.
  - unfold digit_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_digit_zb (Znth i l 0)) with false by
      (unfold is_digit_zb; symmetry; apply Bool.andb_false_intro1; apply Z.leb_gt; lia).
    simpl.
    change (count_by_zb is_digit_zb (sublist 0 i l)) with (digit_count_upto i l).
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hcount_app: forall f a b,
             count_by_zb f (a ++ b) = count_by_zb f a + count_by_zb f b).
  {
    intros f a; induction a as [| x xs IH]; intros b; simpl; [lia |].
    rewrite IH. destruct (f x); lia.
  }
  try rewrite (app_Znth1 0 l (0 :: nil) i) in * by lia.
  entailer!.
  - unfold dot_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_dot_zb (Znth i l 0)) with false by
      (unfold is_dot_zb; symmetry; apply Z.eqb_neq; lia).
    simpl.
    change (count_by_zb is_dot_zb (sublist 0 i l)) with (dot_count_upto i l).
    lia.
  - unfold digit_count_upto.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hcount_app. simpl.
    replace (is_digit_zb (Znth i l 0)) with true by
      (unfold is_digit_zb; symmetry; apply andb_true_intro; split; apply Z.leb_le; lia).
    simpl.
    change (count_by_zb is_digit_zb (sublist 0 i l)) with (digit_count_upto i l).
    lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (i = len) by lia. subst i.
  unfold problem_141_spec. left. split; [| reflexivity].
  unfold file_name_checks. repeat split; try assumption; try lia.
  - replace (Zlength l) with len by lia. rewrite <- H23. lia.
  - replace (Zlength l) with len by lia. rewrite <- H24. lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process.
  entailer!.
  assert (i = len) by lia. subst i.
  unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks in Hc.
  destruct Hc as [_ [_ [_ [_ Hdot]]]].
  replace (Zlength l) with len in Hdot by lia.
  match goal with Hn: numdot = dot_count_upto len l |- _ => rewrite <- Hn in Hdot end.
  lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process.
  entailer!.
  assert (i = len) by lia. subst i.
  unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks in Hc.
  destruct Hc as [_ [_ [_ [Hdig _]]]].
  replace (Zlength l) with len in Hdig by lia.
  match goal with Hn: numdigit = digit_count_upto len l |- _ => rewrite <- Hn in Hdig end.
  lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in * by lia.
  try rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hc.
  replace (Zlength l) with len in * by lia. tauto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, is_alpha in Hc. lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, is_alpha in Hc. lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof.
  pre_process. subst retval.
  try rewrite (app_Znth1 0 l (0 :: nil) 0) in * by lia.
  entailer!. unfold problem_141_spec. right. split; [| reflexivity].
  intros Hc. unfold file_name_checks, is_alpha in Hc. lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof.
  pre_process.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right. split; [intros [Hlen _]; lia | reflexivity].
Qed.
