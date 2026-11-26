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
From SimpleC.EE.CAV.verify_20260710_0600424337_p141_file_name_check Require Import p141_file_name_check_goal.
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
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      right; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_dll.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      right; right; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      left; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_dll.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      right; right; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      right; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_txt.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      left; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      left; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_txt.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      left; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      right; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_exe.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      right; left; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - apply derivable1_sepcon_comm.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite <- (app_Znth1 0 l (0 :: nil) 0) by lia.
      unfold is_alpha.
      left; lia.
    + dump_pre_spatial.
      unfold suffix_ok, suffix_exe.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 4)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 3)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 2)) by lia.
      rewrite <- (app_Znth1 0 l (0 :: nil) (Zlength l - 1)) by lia.
      right; left; repeat split; assumption.
    + dump_pre_spatial.
      unfold digit_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
    + dump_pre_spatial.
      unfold dot_count_upto.
      change (sublist 0 0 l) with (@nil Z).
      reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold digit_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_digit_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_digit_zb.
      unfold is_digit_zb in H12.
      destruct (Z.leb 48 (Znth i l 0)) eqn:Hdigit; simpl.
      * apply Z.leb_le in Hdigit. lia.
      * apply Z.leb_gt in Hdigit. rewrite H12. lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold dot_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_dot_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_dot_zb.
      unfold is_dot_zb in H13.
      destruct (Z.eqb_spec (Znth i l 0) 46).
      * rewrite H13. lia.
      * lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold digit_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_digit_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_digit_zb.
      unfold is_digit_zb in H13.
      destruct (Z.leb 48 (Znth i l 0)) eqn:Hlow;
      destruct (Z.leb (Znth i l 0) 57) eqn:Hhigh; simpl.
      * apply Z.leb_le in Hlow. apply Z.leb_le in Hhigh. lia.
      * rewrite H13. lia.
      * apply Z.leb_gt in Hlow. lia.
      * apply Z.leb_gt in Hlow. lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold dot_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_dot_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_dot_zb.
      unfold is_dot_zb in H14.
      destruct (Z.eqb_spec (Znth i l 0) 46).
      * lia.
      * rewrite H14. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold digit_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_digit_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_digit_zb.
      unfold is_digit_zb in H12.
      destruct (Z.leb 48 (Znth i l 0)) eqn:Hdigit; simpl.
      * apply Z.leb_le in Hdigit. lia.
      * apply Z.leb_gt in Hdigit. rewrite H12. lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold dot_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_dot_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_dot_zb.
      unfold is_dot_zb in H13.
      destruct (Z.eqb_spec (Znth i l 0) 46).
      * lia.
      * rewrite H13. lia.
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold digit_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_digit_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_digit_zb.
      unfold is_digit_zb in H13.
      destruct (Z.leb 48 (Znth i l 0)) eqn:Hlow;
      destruct (Z.leb (Znth i l 0) 57) eqn:Hhigh; simpl.
      * rewrite H13. lia.
      * apply Z.leb_gt in Hhigh. lia.
      * apply Z.leb_gt in Hlow. lia.
      * apply Z.leb_gt in Hlow. lia.
    + dump_pre_spatial.
      assert (Hi_range : 0 <= i < Zlength l).
      { assert (Hrange_len : 0 <= i < len) by lia.
        split; [lia|].
        destruct (Z_lt_ge_dec i (Zlength l)); [lia|].
        match goal with
        | Hnz_all : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
            pose proof (Hnz_all i Hrange_len) as Hnz
        end;
        unfold Znth in Hnz.
        rewrite nth_overflow in Hnz by (rewrite Zlength_correct in *; lia).
        contradiction.
      }
      repeat rewrite (app_Znth1 0 l (0 :: nil) i) in * by exact Hi_range.
      assert (Hsplit :
        sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
      { rewrite (sublist_split 0 (i + 1) i l); try lia.
        rewrite (sublist_single 0 i l) by exact Hi_range.
        reflexivity. }
      assert (Happ : forall f prefix x,
        count_by_zb f (prefix ++ x :: nil) =
        count_by_zb f prefix + (if f x then 1 else 0)).
      { intros f prefix.
        induction prefix as [| a prefix IH]; intros x; simpl.
        - destruct (f x); lia.
        - rewrite IH. destruct (f a); lia.
      }
      unfold dot_count_upto in *.
      rewrite Hsplit.
      rewrite (Happ is_dot_zb (sublist 0 i l) (Znth i l 0)).
      unfold is_dot_zb.
      unfold is_dot_zb in H14.
      destruct (Z.eqb_spec (Znth i l 0) 46).
      * lia.
      * rewrite H14. lia.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - prop_apply (CharArray.full_Zlength file_name_pre (len + 1) (app l (cons 0 nil))).
    Intros_p Hlen.
    split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (i = len) by lia.
    subst i.
    assert (Zlength l = len) as Hzlen.
    { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. simpl in Hlen. lia. }
    unfold p141_file_name_check.problem_141_spec,
      p141_file_name_check.file_name_checks in *.
    left; split.
    + rewrite Hzlen in *.
      repeat split; try assumption; lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - prop_apply (CharArray.full_Zlength file_name_pre (len + 1) (app l (cons 0 nil))).
    Intros_p Hlen.
    split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (i = len) by lia.
    subst i.
    assert (Zlength l = len) as Hzlen.
    { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. simpl in Hlen. lia. }
    unfold p141_file_name_check.problem_141_spec,
      p141_file_name_check.file_name_checks in *.
    rewrite Hzlen in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & _ & _ & Hdots).
      lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel (CharArray.full file_name_pre (len + 1) (app l (cons 0 nil))).
  - prop_apply (CharArray.full_Zlength file_name_pre (len + 1) (app l (cons 0 nil))).
    Intros_p Hlen.
    split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    assert (i = len) by lia.
    subst i.
    assert (Zlength l = len) as Hzlen.
    { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. simpl in Hlen. lia. }
    unfold p141_file_name_check.problem_141_spec,
      p141_file_name_check.file_name_checks in *.
    rewrite Hzlen in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & _ & Hdigits & _).
      lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold p141_file_name_check.problem_141_spec,
      p141_file_name_check.file_name_checks,
      p141_file_name_check.suffix_ok in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]].
      * destruct Htxt as (Hdot & _). contradiction.
      * destruct Hexe as (Hdot & _). contradiction.
      * destruct Hdll as (Hdot & _). contradiction.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold p141_file_name_check.problem_141_spec,
      p141_file_name_check.file_name_checks,
      p141_file_name_check.suffix_ok in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]].
      * destruct Htxt as (Hdot & _). contradiction.
      * destruct Hexe as (Hdot & _). contradiction.
      * destruct Hdll as (Hdot & _). contradiction.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    repeat rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, suffix_ok, suffix_txt, suffix_exe, suffix_dll in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & _ & Hsuff & _ & _).
      destruct Hsuff as [Htxt | [Hexe | Hdll]];
        unfold suffix_txt, suffix_exe, suffix_dll in *;
        repeat match goal with
        | H : _ /\ _ |- _ => destruct H
        end;
        congruence.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, is_alpha in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & Halpha & _ & _ & _).
      destruct Halpha; lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, is_alpha in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & Halpha & _ & _ & _).
      destruct Halpha; lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    rewrite app_Znth1 in * by lia.
    unfold problem_141_spec, file_name_checks, is_alpha in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (_ & Halpha & _ & _ & _).
      destruct Halpha; lia.
    + reflexivity.
Qed.

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    unfold problem_141_spec, file_name_checks in *.
    right; split.
    + intro Hcheck.
      destruct Hcheck as (Hlen5 & _).
      lia.
    + reflexivity.
Qed.
