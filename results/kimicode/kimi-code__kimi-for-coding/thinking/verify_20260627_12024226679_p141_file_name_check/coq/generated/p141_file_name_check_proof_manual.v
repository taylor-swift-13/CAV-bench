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
From SimpleC.EE.CAV.verify_20260627_12024226679_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process. entailer!.
  - rewrite H8; apply derives_refl.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) by Lia.lia; reflexivity.
  - rewrite H8; rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) by Lia.lia; reflexivity.
  - rewrite (app_Znth1 0 l (0 :: nil) 0) by Lia.lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process. entailer!.
  - (* digit count unchanged *)
    assert (forall ls x, count_by_zb is_digit_zb (ls ++ x :: nil) = count_by_zb is_digit_zb ls + (if is_digit_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_digit_zb x); reflexivity | rewrite IHls; destruct (is_digit_zb a); destruct (is_digit_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold digit_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H11.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_dot_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_dot_zb. rewrite Z.eqb_neq. Lia.lia.
    Lia.lia.
  - (* dot count +1 *)
    assert (forall ls x, count_by_zb is_dot_zb (ls ++ x :: nil) = count_by_zb is_dot_zb ls + (if is_dot_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_dot_zb x); reflexivity | rewrite IHls; destruct (is_dot_zb a); destruct (is_dot_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold dot_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H12.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_dot_zb (Znth i (l ++ 0 :: nil) 0)) with true.
    + reflexivity.
    + symmetry. unfold is_dot_zb. rewrite Z.eqb_eq. Lia.lia.
    Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process. entailer!.
  - (* digit count unchanged *)
    assert (forall ls x, count_by_zb is_digit_zb (ls ++ x :: nil) = count_by_zb is_digit_zb ls + (if is_digit_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_digit_zb x); reflexivity | rewrite IHls; destruct (is_digit_zb a); destruct (is_digit_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold digit_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H11.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_digit_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_digit_zb. rewrite andb_false_iff, Z.leb_gt, Z.leb_le. left. Lia.lia.
    Lia.lia.
  - (* dot count unchanged *)
    assert (forall ls x, count_by_zb is_dot_zb (ls ++ x :: nil) = count_by_zb is_dot_zb ls + (if is_dot_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_dot_zb x); reflexivity | rewrite IHls; destruct (is_dot_zb a); destruct (is_dot_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold dot_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H12.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_dot_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_dot_zb. rewrite Z.eqb_neq. Lia.lia.
    Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process. entailer!.
  - (* digit count unchanged *)
    assert (forall ls x, count_by_zb is_digit_zb (ls ++ x :: nil) = count_by_zb is_digit_zb ls + (if is_digit_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_digit_zb x); reflexivity | rewrite IHls; destruct (is_digit_zb a); destruct (is_digit_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold digit_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H11.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_digit_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_digit_zb. rewrite andb_false_iff, Z.leb_le, Z.leb_gt. right. Lia.lia.
    Lia.lia.
  - (* dot count unchanged *)
    assert (forall ls x, count_by_zb is_dot_zb (ls ++ x :: nil) = count_by_zb is_dot_zb ls + (if is_dot_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_dot_zb x); reflexivity | rewrite IHls; destruct (is_dot_zb a); destruct (is_dot_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold dot_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H12.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_dot_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_dot_zb. rewrite Z.eqb_neq. Lia.lia.
    Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process. entailer!.
  - (* dot count unchanged *)
    assert (forall ls x, count_by_zb is_dot_zb (ls ++ x :: nil) = count_by_zb is_dot_zb ls + (if is_dot_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_dot_zb x); reflexivity | rewrite IHls; destruct (is_dot_zb a); destruct (is_dot_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold dot_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H12.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_dot_zb (Znth i (l ++ 0 :: nil) 0)) with false.
    + reflexivity.
    + symmetry. unfold is_dot_zb. rewrite Z.eqb_neq. Lia.lia.
    Lia.lia.
  - (* digit count +1 *)
    assert (forall ls x, count_by_zb is_digit_zb (ls ++ x :: nil) = count_by_zb is_digit_zb ls + (if is_digit_zb x then 1 else 0)).
    { induction ls; simpl; intros; [destruct (is_digit_zb x); reflexivity | rewrite IHls; destruct (is_digit_zb a); destruct (is_digit_zb x); Lia.lia]. }
    assert (sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0) :: nil).
    { rewrite (sublist_split 0 i (i + 1) l) by Lia.lia. rewrite (sublist_single 0 (Znth i l 0) i l) by Lia.lia. reflexivity. }
    unfold digit_count_upto in *. rewrite H18 in *. rewrite H17.
    rewrite H11.
    assert (Znth i l 0 = Znth i (l ++ 0 :: nil) 0).
    { symmetry. apply app_Znth1; Lia.lia. }
    rewrite H19. replace (is_digit_zb (Znth i (l ++ 0 :: nil) 0)) with true.
    + reflexivity.
    + symmetry. unfold is_digit_zb. rewrite andb_true_iff, Z.leb_le, Z.leb_le. split; Lia.lia.
    Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. left. split; [ | reflexivity].
  assert (i = len) by Lia.lia. rewrite H21 in H11, H12, H13, H14. rewrite H6.
  split; [ Lia.lia | ].
  split; [ rewrite <- H15; auto | ].
  split; [ auto | ].
  split; [ unfold digit_count_upto in *; Lia.lia | unfold dot_count_upto in *; Lia.lia ].
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  assert (i = len) by Lia.lia. rewrite H21 in H11, H12, H13, H14. rewrite H6.
  intro. destruct H22 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  assert (i = len) by Lia.lia. rewrite H21 in H11, H12, H13, H14. rewrite H6.
  intro. destruct H22 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    rewrite H5 in H;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in H by Lia.lia;
    rewrite Hdot4 in H; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    rewrite H5 in H;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 4)) in H by Lia.lia;
    rewrite Hdot4 in H; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _ Hdot1]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _ Hdot1]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 Hdot2 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 Hdot2 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    rewrite H5 in H;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
    rewrite Hdot4 in H; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    rewrite H5 in H;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
    rewrite Hdot4 in H; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _ Hdot2]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _ Hdot2]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _ _ Hdot1]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _ _ Hdot1]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 Hdot2 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 Hdot2 _]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 2)) in H0 by Lia.lia;
    rewrite Hdot2 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _ Hdot1]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H13 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  destruct Hsuff as [Htxt | [Hexe | Hdll]];
    [ unfold suffix_txt in Htxt; destruct Htxt as [Hdot4 _]
    | unfold suffix_exe in Hexe; destruct Hexe as [Hdot4 _]
    | unfold suffix_dll in Hdll; destruct Hdll as [Hdot4 _ Hdot1]];
    rewrite H9 in Hdot4;
    try (rewrite H5 in H;
         rewrite (app_Znth1 0 l (0 :: nil) (len - 3)) in H by Lia.lia;
         rewrite Hdot4 in H; contradiction).
    rewrite H5 in H0;
    rewrite (app_Znth1 0 l (0 :: nil) (len - 1)) in H0 by Lia.lia;
    rewrite Hdot1 in H0; contradiction.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H12 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  unfold is_alpha in Halpha.
  rewrite H9 in H0.
  rewrite (app_Znth1 0 l (0 :: nil) 0) in H0 by Lia.lia.
  Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H12 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  unfold is_alpha in Halpha.
  rewrite H9 in H0, H1.
  rewrite (app_Znth1 0 l (0 :: nil) 0) in H0, H1 by Lia.lia.
  Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H12 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  unfold is_alpha in Halpha.
  rewrite H9 in H0.
  rewrite (app_Znth1 0 l (0 :: nil) 0) in H0 by Lia.lia.
  Lia.lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof.
  pre_process. entailer!.
  unfold problem_141_spec, file_name_checks. right. split; [ | reflexivity].
  intro. destruct H12 as [Hlen [Halpha [Hsuff [Hdigit Hdot]]]].
  rewrite H5 in H. rewrite H10 in H.
  Lia.lia.
Qed.
