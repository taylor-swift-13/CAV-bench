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
From SimpleC.EE.CAV.verify_20260630_21141118817_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_entail_wit_2 : p141_file_name_check_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [Hlen _].
    rewrite H7 in Hlen.
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_4 : p141_file_name_check_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    rewrite app_Znth1 by lia.
    reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_1 : p141_file_name_check_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold is_alpha.
    left; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_2 : p141_file_name_check_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold is_alpha.
    right; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_3 : p141_file_name_check_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [Halpha _]].
    unfold is_alpha in Halpha.
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_4 : p141_file_name_check_entail_wit_5_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [Halpha _]].
    unfold is_alpha in Halpha.
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5_5 : p141_file_name_check_entail_wit_5_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [Halpha _]].
    unfold is_alpha in Halpha.
    lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_8 : p141_file_name_check_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    all: rewrite app_Znth1 by lia; reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_1 : p141_file_name_check_entail_wit_9_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold suffix_ok, suffix_dll.
    right; right.
    replace (Zlength l) with len by lia.
    repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_2 : p141_file_name_check_entail_wit_9_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_3 : p141_file_name_check_entail_wit_9_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_4 : p141_file_name_check_entail_wit_9_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold suffix_ok, suffix_txt.
    left.
    replace (Zlength l) with len by lia.
    repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_5 : p141_file_name_check_entail_wit_9_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_6 : p141_file_name_check_entail_wit_9_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_7 : p141_file_name_check_entail_wit_9_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_8 : p141_file_name_check_entail_wit_9_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_9 : p141_file_name_check_entail_wit_9_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_10 : p141_file_name_check_entail_wit_9_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold suffix_ok, suffix_exe.
    right; left.
    replace (Zlength l) with len by lia.
    repeat split; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_9_11 : p141_file_name_check_entail_wit_9_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    intros _.
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [Hsuf _]]].
    unfold suffix_ok, suffix_txt, suffix_exe, suffix_dll in Hsuf.
    replace (Zlength l) with len in Hsuf by lia.
    destruct Hsuf as [[? [? [? ?]]] | [[? [? [? ?]]] | [? [? [? ?]]]]]; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_12 : p141_file_name_check_entail_wit_12.
Proof.
  pre_process.
  subst numdigit; subst numdot; subst i.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_13_1 : p141_file_name_check_entail_wit_13_1.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth i (l ++ 0 :: nil) 0] |- _ => progress (rewrite app_Znth1 in H by lia)
  | |- context [Znth i (l ++ 0 :: nil) 0] => progress (rewrite app_Znth1 by lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    assert (Hcount_app: forall (f: Z -> bool) xs ys,
      count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
    { intros f xs ys. induction xs as [|x xs IH]; simpl; [lia | rewrite IH; destruct (f x); lia]. }
    unfold digit_count_upto in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    replace (is_digit_zb (Znth i l 0)) with true.
    + simpl.
      match goal with
      | Hcnt: numdigit = count_by_zb is_digit_zb (sublist 0 i l) |- _ =>
          rewrite <- Hcnt; lia
      end.
    + unfold is_digit_zb.
      replace ((48 <=? Znth i l 0)%Z) with true by (symmetry; apply Z.leb_le; lia).
      replace ((Znth i l 0 <=? 57)%Z) with true by (symmetry; apply Z.leb_le; lia).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_13_2 : p141_file_name_check_entail_wit_13_2.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth i (l ++ 0 :: nil) 0] |- _ => progress (rewrite app_Znth1 in H by lia)
  | |- context [Znth i (l ++ 0 :: nil) 0] => progress (rewrite app_Znth1 by lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    assert (Hcount_app: forall (f: Z -> bool) xs ys,
      count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
    { intros f xs ys. induction xs as [|x xs IH]; simpl; [lia | rewrite IH; destruct (f x); lia]. }
    unfold digit_count_upto in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    replace (is_digit_zb (Znth i l 0)) with false.
    + simpl.
      match goal with
      | Hcnt: numdigit = count_by_zb is_digit_zb (sublist 0 i l) |- _ =>
          rewrite <- Hcnt; lia
      end.
    + unfold is_digit_zb.
      replace ((48 <=? Znth i l 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_13_3 : p141_file_name_check_entail_wit_13_3.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth i (l ++ 0 :: nil) 0] |- _ => progress (rewrite app_Znth1 in H by lia)
  | |- context [Znth i (l ++ 0 :: nil) 0] => progress (rewrite app_Znth1 by lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    assert (Hcount_app: forall (f: Z -> bool) xs ys,
      count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
    { intros f xs ys. induction xs as [|x xs IH]; simpl; [lia | rewrite IH; destruct (f x); lia]. }
    unfold digit_count_upto in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    replace (is_digit_zb (Znth i l 0)) with false.
    + simpl.
      match goal with
      | Hcnt: numdigit = count_by_zb is_digit_zb (sublist 0 i l) |- _ =>
          rewrite <- Hcnt; lia
      end.
    + unfold is_digit_zb.
      replace ((Znth i l 0 <=? 57)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      destruct ((48 <=? Znth i l 0)%Z); reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_14_1 : p141_file_name_check_entail_wit_14_1.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth i (l ++ 0 :: nil) 0] |- _ => progress (rewrite app_Znth1 in H by lia)
  | |- context [Znth i (l ++ 0 :: nil) 0] => progress (rewrite app_Znth1 by lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    assert (Hcount_app: forall (f: Z -> bool) xs ys,
      count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
    { intros f xs ys. induction xs as [|x xs IH]; simpl; [lia | rewrite IH; destruct (f x); lia]. }
    unfold dot_count_upto in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    replace (is_dot_zb (Znth i l 0)) with true.
    + simpl.
      match goal with
      | Hcnt: numdot = count_by_zb is_dot_zb (sublist 0 i l) |- _ =>
          rewrite <- Hcnt; lia
      end.
    + unfold is_dot_zb.
      symmetry; apply Z.eqb_eq; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_14_2 : p141_file_name_check_entail_wit_14_2.
Proof.
  pre_process.
  repeat match goal with
  | H: context [Znth i (l ++ 0 :: nil) 0] |- _ => progress (rewrite app_Znth1 in H by lia)
  | |- context [Znth i (l ++ 0 :: nil) 0] => progress (rewrite app_Znth1 by lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    assert (Hcount_app: forall (f: Z -> bool) xs ys,
      count_by_zb f (xs ++ ys) = count_by_zb f xs + count_by_zb f ys).
    { intros f xs ys. induction xs as [|x xs IH]; simpl; [lia | rewrite IH; destruct (f x); lia]. }
    unfold dot_count_upto in *.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite Hcount_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    replace (is_dot_zb (Znth i l 0)) with false.
    + simpl.
      match goal with
      | Hcnt: numdot = count_by_zb is_dot_zb (sublist 0 i l) |- _ =>
          rewrite <- Hcnt; lia
      end.
    + unfold is_dot_zb.
      symmetry; apply Z.eqb_neq; lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_16 : p141_file_name_check_entail_wit_16.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    + replace len with i by lia; assumption.
    + replace len with i by lia; assumption.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_17 : p141_file_name_check_entail_wit_17.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [_ [Hdigits _]]]].
    match goal with
    | Hlen: Zlength l = len,
      Hcnt: numdigit = digit_count_upto len l,
      Hgt: numdigit > 3 |- _ =>
        rewrite Hlen in Hdigits; rewrite <- Hcnt in Hdigits; lia
    end.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_18 : p141_file_name_check_entail_wit_18.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    unfold problem_141_spec, file_name_checks.
    right; split; [| reflexivity].
    intros [_ [_ [_ [_ Hdot]]]].
    match goal with
    | Hlen: Zlength l = len,
      Hcnt: numdot = dot_count_upto len l,
      Hneq: numdot <> 1 |- _ =>
        rewrite Hlen in Hdot; rewrite <- Hcnt in Hdot; lia
    end.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_19 : p141_file_name_check_entail_wit_19.
Proof.
  pre_process.
  assert (Hchecks: file_name_checks l).
  {
    unfold file_name_checks.
    repeat split; try solve [lia | assumption].
    - match goal with
      | Hlen: Zlength l = len,
        Hcnt: numdigit = digit_count_upto len l,
        Hle: numdigit <= 3 |- _ =>
          rewrite Hlen; rewrite <- Hcnt; lia
      end.
    - match goal with
      | Hlen: Zlength l = len,
        Hcnt: numdot = dot_count_upto len l,
        Heq: numdot = 1 |- _ =>
          rewrite Hlen; rewrite <- Hcnt; lia
      end.
  }
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    all: dump_pre_spatial; try solve [lia | assumption | congruence | auto | intros; lia].
    unfold problem_141_spec.
    left; split; [exact Hchecks | reflexivity].
Qed.
