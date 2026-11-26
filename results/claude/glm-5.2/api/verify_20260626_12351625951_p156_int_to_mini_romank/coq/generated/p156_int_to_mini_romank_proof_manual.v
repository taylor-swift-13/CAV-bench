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
From SimpleC.EE.CAV.verify_20260626_12351625951_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma Znth_in : forall (l : list Z) k d, 0 <= k < Zlength l -> In (Znth k l d) l.
Proof.
  induction l as [|a l IH]; intros k d Hk.
  - rewrite Zlength_nil in Hk. lia.
  - rewrite Zlength_cons in Hk. destruct (Z.eq_dec k 0); subst.
    + left; reflexivity.
    + right; apply IH; lia.
Qed.

Lemma roman_digit_list_nonzero : forall one ten five digit,
  one <> 0 -> ten <> 0 -> five <> 0 ->
  forall e, In e (roman_digit_list one ten five digit) -> e <> 0.
Proof.
  intros one ten five digit Hone Hten Hfive e Hin.
  unfold roman_digit_list in Hin.
  destruct digit as [|p|p]; simpl in Hin; try contradiction.
  destruct p as [|p|p]; simpl in Hin; try contradiction.
  destruct p as [|p|p]; simpl in Hin; try contradiction.
  destruct p as [|p|p]; simpl in Hin; try contradiction.
  destruct p as [|p|p]; simpl in Hin; try contradiction.
  contradiction.
Qed.

Lemma roman_thousand_list_nonzero : forall number e,
  In e (roman_thousand_list number) -> e <> 0.
Proof.
  intros number e Hin. unfold roman_thousand_list in Hin.
  destruct (Z.eqb number 1000) eqn:E; simpl in Hin; try contradiction.
  subst e. lia.
Qed.

Lemma roman_prefix2_list_nonzero : forall number e,
  In e (roman_prefix2_list number) -> e <> 0.
Proof.
  intros number e Hin. unfold roman_prefix2_list in Hin.
  apply in_app_or in Hin. destruct Hin as [Hin|Hin].
  - unfold roman_prefix1_list in Hin. apply in_app_or in Hin.
    destruct Hin as [Hin|Hin].
    + eapply roman_thousand_list_nonzero; eauto.
    + eapply roman_digit_list_nonzero; eauto; try lia; try lia; try lia.
  - eapply roman_digit_list_nonzero; eauto; try lia; try lia; try lia.
Qed.

Lemma proof_of_append_roman_digit_return_wit_1 : append_roman_digit_return_wit_1.
Proof. intros. pre_process. Exists (one_pre :: ten_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) with (pos_pre + 2) by lia.
    replace (app (app prefix (cons one_pre nil)) (cons ten_pre nil))
      with (app prefix (cons one_pre (cons ten_pre nil)))
      by (rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_2 : append_roman_digit_return_wit_2.
Proof. intros. pre_process. Exists (five_pre :: one_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace (((pos_pre + 1) + 1) + 1) + 1 with (pos_pre + 4) by lia.
    replace ((pos_pre + 3) + 1) with (pos_pre + 4) by lia.
    replace (app (app (app (app prefix (cons five_pre nil)) (cons one_pre nil)) (cons one_pre nil)) (cons one_pre nil))
      with (app prefix (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))))
      by (repeat rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_3 : append_roman_digit_return_wit_3.
Proof. intros. pre_process. Exists (five_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) + 1 with (pos_pre + 3) by lia.
    replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
    replace (app (app (app prefix (cons five_pre nil)) (cons one_pre nil)) (cons one_pre nil))
      with (app prefix (cons five_pre (cons one_pre (cons one_pre nil))))
      by (repeat rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_4 : append_roman_digit_return_wit_4.
Proof. intros. pre_process. Exists (five_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (app (app prefix (cons five_pre nil)) (cons one_pre nil))
      with (app prefix (cons five_pre (cons one_pre nil)))
      by (rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_5 : append_roman_digit_return_wit_5.
Proof. intros. pre_process. Exists (five_pre :: nil).
  split_pure_spatial. cancel.
  split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_6 : append_roman_digit_return_wit_6.
Proof. intros. pre_process. Exists (one_pre :: five_pre :: nil).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (app (app prefix (cons one_pre nil)) (cons five_pre nil))
      with (app prefix (cons one_pre (cons five_pre nil)))
      by (rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_7 : append_roman_digit_return_wit_7.
Proof. intros. pre_process. Exists (one_pre :: one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace ((pos_pre + 1) + 1) + 1 with (pos_pre + 3) by lia.
    replace (pos_pre + 2 + 1) with (pos_pre + 3) by lia.
    replace (app (app (app prefix (cons one_pre nil)) (cons one_pre nil)) (cons one_pre nil))
      with (app prefix (cons one_pre (cons one_pre (cons one_pre nil))))
      by (repeat rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_8 : append_roman_digit_return_wit_8.
Proof. intros. pre_process. Exists (one_pre :: one_pre :: nil).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1) with (pos_pre + 2) by lia.
    replace (app (app prefix (cons one_pre nil)) (cons one_pre nil))
      with (app prefix (cons one_pre (cons one_pre nil)))
      by (rewrite <- app_assoc; simpl; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_9 : append_roman_digit_return_wit_9.
Proof. intros. pre_process. Exists (one_pre :: nil).
  split_pure_spatial. cancel.
  split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_append_roman_digit_return_wit_10 : append_roman_digit_return_wit_10.
Proof. intros. pre_process. Exists nil.
  split_pure_spatial.
  - replace (app prefix nil) with prefix by (rewrite app_nil_r; reflexivity). cancel.
  - split_pures; unfold roman_digit, roman_digit_list; reflexivity ||
    (dump_pre_spatial; first [ lia | simpl; lia ]).
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_1 : p156_int_to_mini_romank_entail_wit_1_1.
Proof. intros. pre_process. Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 64).
  - split_pures.
    + dump_pre_spatial. unfold roman_thousand_list.
      assert (Hneq : (number_pre =? 1000)%Z = false) by (apply Z.eqb_neq; auto).
      rewrite Hneq. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_1_2 : p156_int_to_mini_romank_entail_wit_1_2.
Proof. intros. pre_process. Exists (109 :: nil).
  split_pure_spatial.
  - simpl. replace (0 + 1) with 1 by lia.
    replace (retval + 0 * sizeof(CHAR)) with retval by lia. cancel.
  - split_pures.
    + dump_pre_spatial. unfold roman_thousand_list.
      assert (Heq : (number_pre =? 1000)%Z = true) by (apply Z.eqb_eq; auto).
      rewrite Heq. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. assert (0 <= (number_pre / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_2 : p156_int_to_mini_romank_entail_wit_2.
Proof. intros. pre_process. Exists (app prefix_l chunk).
  split_pure_spatial.
  - cancel (CharArray.full out retval (app prefix_l chunk)).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial. unfold roman_prefix1_list, roman_thousand_list.
      rewrite H3. destruct (Z.eqb original 1000). reflexivity. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. rewrite Zlength_app, H4, H2. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. assert (0 <= (number / 10) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. assert (0 <= (number / 10) mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p156_int_to_mini_romank_entail_wit_3 : p156_int_to_mini_romank_entail_wit_3.
Proof. intros. pre_process. Exists (app prefix_l2 chunk).
  split_pure_spatial.
  - cancel (CharArray.full out retval (app prefix_l2 chunk)).
    cancel (CharArray.undef_seg out retval 64).
  - split_pures.
    + dump_pre_spatial. unfold roman_prefix2_list, roman_prefix1_list.
      rewrite H4. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. rewrite Zlength_app, H5, H2. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. assert (0 <= number mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
    + dump_pre_spatial. assert (0 <= number mod 10 < 10) by (apply Z.mod_pos_bound; lia). lia.
Qed.

Lemma proof_of_p156_int_to_mini_romank_return_wit_1 : p156_int_to_mini_romank_return_wit_1.
Proof. intros. pre_process. Exists (app prefix_l3 chunk) retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. intros k Hk.
      assert (Hin : In (Znth k (app prefix_l3 chunk) 0) (app prefix_l3 chunk)).
      { apply Znth_in. rewrite Zlength_app in Hk. lia. }
      apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * rewrite H8 in Hin. eapply roman_prefix2_list_nonzero; eauto.
      * unfold roman_digit in H0. rewrite H0 in Hin.
        eapply roman_digit_list_nonzero; eauto; try lia; try lia; try lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, H9, H2. reflexivity.
    + dump_pre_spatial. unfold problem_156_spec. split.
      * unfold problem_156_pre in H11. exact H11.
      * unfold roman_output_list. rewrite H8.
        unfold roman_digit in H0. rewrite H0.
        rewrite H10. rewrite H1. reflexivity.
Qed.
