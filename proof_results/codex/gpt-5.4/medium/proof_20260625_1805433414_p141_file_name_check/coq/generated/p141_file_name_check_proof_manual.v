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
From SimpleC.EE.CAV.proof_20260625_1805433414_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p141_file_name_check.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H0 by lia.
  right.
  subst retval.
  entailer!.
  unfold is_alpha; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  right.
  subst retval.
  entailer!.
  unfold is_alpha; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  subst retval.
  entailer!.
  unfold is_alpha; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  subst retval.
  entailer!.
  unfold is_alpha; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  left.
  subst retval.
  entailer!.
  unfold is_alpha; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  right.
  entailer!.
  unfold suffix_ok, suffix_dll.
  right; right; repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  right.
  entailer!.
  unfold suffix_ok, suffix_txt.
  left; repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_5 : p141_file_name_check_entail_wit_2_5.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_6 : p141_file_name_check_entail_wit_2_6.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_7 : p141_file_name_check_entail_wit_2_7.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_8 : p141_file_name_check_entail_wit_2_8.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_9 : p141_file_name_check_entail_wit_2_9.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_10 : p141_file_name_check_entail_wit_2_10.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  right.
  entailer!.
  unfold suffix_ok, suffix_exe.
  right; left; repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_11 : p141_file_name_check_entail_wit_2_11.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  left.
  entailer!.
  unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll.
  intros [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_4 : p141_file_name_check_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  all: try lia.
  - unfold digit_count_upto, count_by_zb.
    simpl. reflexivity.
  - unfold dot_count_upto, count_by_zb.
    simpl. reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_1 : p141_file_name_check_entail_wit_5_1.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H0 by lia.
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sublist_single by exact Hi.
    reflexivity. }
  assert (Hcount_app : forall f xs ys, count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
  { intros f xs; induction xs as [|x xs IH]; intros ys; simpl; lia. }
  entailer!; try lia.
  - unfold digit_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl.
    unfold is_digit_zb.
    rewrite H.
    simpl. lia.
  - unfold dot_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl.
    unfold is_dot_zb.
    rewrite H.
    simpl. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_2 : p141_file_name_check_entail_wit_5_2.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sublist_single by exact Hi.
    reflexivity. }
  assert (Hcount_app : forall f xs ys, count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
  { intros f xs; induction xs as [|x xs IH]; intros ys; simpl; lia. }
  assert (Hdot_false : is_dot_zb (Znth i l 0) = false).
  { unfold is_dot_zb. apply Z.eqb_neq. lia. }
  assert (Hdigit_false : is_digit_zb (Znth i l 0) = false).
  { unfold is_digit_zb.
    assert (Z.leb 48 (Znth i l 0) = true) by (apply Z.leb_le; lia).
    assert (Z.leb (Znth i l 0) 57 = false) by (apply Z.leb_gt; lia).
    rewrite H2, H3. reflexivity. }
  entailer!; try lia.
  - unfold digit_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdigit_false. lia.
  - unfold dot_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdot_false. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_3 : p141_file_name_check_entail_wit_5_3.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sublist_single by exact Hi.
    reflexivity. }
  assert (Hcount_app : forall f xs ys, count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
  { intros f xs; induction xs as [|x xs IH]; intros ys; simpl; lia. }
  assert (Hdot_false : is_dot_zb (Znth i l 0) = false).
  { unfold is_dot_zb. apply Z.eqb_neq. lia. }
  assert (Hdigit_false : is_digit_zb (Znth i l 0) = false).
  { unfold is_digit_zb.
    assert (Z.leb 48 (Znth i l 0) = false) by (apply Z.leb_gt; lia).
    rewrite H2. reflexivity. }
  entailer!; try lia.
  - unfold digit_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdigit_false. lia.
  - unfold dot_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdot_false. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_4 : p141_file_name_check_entail_wit_5_4.
Proof.
  pre_process.
  repeat rewrite app_Znth1 in * by lia.
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Hsplit : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sublist_single by exact Hi.
    reflexivity. }
  assert (Hcount_app : forall f xs ys, count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
  { intros f xs; induction xs as [|x xs IH]; intros ys; simpl; lia. }
  assert (Hdot_false : is_dot_zb (Znth i l 0) = false).
  { unfold is_dot_zb. apply Z.eqb_neq. lia. }
  assert (Hdigit_true : is_digit_zb (Znth i l 0) = true).
  { unfold is_digit_zb.
    assert (Z.leb 48 (Znth i l 0) = true) by (apply Z.leb_le; lia).
    assert (Z.leb (Znth i l 0) 57 = true) by (apply Z.leb_le; lia).
    rewrite H2, H3. reflexivity. }
  entailer!; try lia.
  - unfold digit_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdigit_true. lia.
  - unfold dot_count_upto in *.
    rewrite Hsplit, Hcount_app.
    simpl. rewrite Hdot_false. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_6 : p141_file_name_check_entail_wit_6.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  entailer!.
  unfold file_name_checks.
  repeat split; auto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_141_spec.
  left; auto.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right; intros [? [? [? [? ?]]]].
  lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right; intros [? [? [? [? ?]]]].
  lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right; intros [? [? [? [? ?]]]].
  contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right; intros [? [? [? ?]]].
  contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold problem_141_spec, file_name_checks.
  right; intros [? _].
  lia.
Qed.
