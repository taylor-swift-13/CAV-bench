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
From SimpleC.EE.CAV.verify_20260618_12523522394_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p010_make_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      intros k2 [? ?].
      destruct (Z.eq_dec k2 (i - start_pre)).
      * subst k2.
        replace (start_pre + (i - start_pre)) with i by lia.
        replace (n_pre - 1 - (i - start_pre)) with j by lia.
        rewrite app_Znth1 in H by lia.
        rewrite app_Znth1 in H by lia.
        exact H.
      * apply H13.
        lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold pal_suffix.
      split.
      * lia.
      * intros k [? ?] ?.
        replace (Zlength l - 1 - k) with (n_pre - 1 - k) by lia.
        apply H12.
        lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      intro Hpal.
      unfold pal_suffix in Hpal.
      destruct Hpal as [_ Hpal].
      specialize (Hpal (i - start_pre)).
      assert (0 <= i - start_pre < Zlength l - start_pre) by lia.
      assert (i - start_pre < Zlength l - start_pre - 1 - (i - start_pre)) by lia.
      specialize (Hpal H14 H15).
      replace (start_pre + (i - start_pre)) with i in Hpal by lia.
      replace (Zlength l - 1 - (i - start_pre)) with j in Hpal by lia.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      contradiction.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      unfold pal_suffix.
      split.
      * lia.
      * intros k [? ?] ?.
        lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    change (2147483647 ÷ 2) with 1073741823 in H0.
    lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    change (2147483647 ÷ 2) with 1073741823 in H0.
    lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold first_pal_suffix.
    split.
    + lia.
    + split.
      * exact H2.
      * intros t ?.
        apply H15.
        lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    intros t [? ?].
    destruct (Z.eq_dec t i).
    + subst t; assumption.
    + apply H15.
      lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    intros t ?.
    apply H10.
    lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4_1 : p010_make_palindrome_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    assert (len = 0) as Hlen0.
    {
      destruct (Z.eq_dec len 0) as [-> | Hnz]; [reflexivity |].
      assert (0 < len) by lia.
      lazymatch goal with
      | Hno : forall t : Z, 0 <= t /\ t < len -> ~ pal_suffix t l |- _ =>
          specialize (Hno (len - 1));
          assert (0 <= len - 1 /\ len - 1 < len) as Hlast by lia;
          specialize (Hno Hlast);
          exfalso; apply Hno;
          unfold pal_suffix;
          split;
          [lia | intros k ? ?; lia]
      end.
    }
    subst len.
    unfold first_pal_suffix, pal_suffix.
    repeat split; try lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_seg retval 0 ((len + best) + 1)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) (make_pal_output best l))
    with (sublist 0 i (make_pal_output best l) ++
          Znth i (l ++ 0 :: nil) 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i (make_pal_output best l))
      by (unfold make_pal_output; try rewrite Zlength_app;
          pose proof (Zlength_nonneg (rev (firstn (Z.to_nat best) l))); lia).
    rewrite (@sublist_single Z 0)
      by (unfold make_pal_output; rewrite Zlength_app;
          pose proof (Zlength_nonneg (rev (firstn (Z.to_nat best) l))); lia).
    f_equal.
    unfold make_pal_output.
    rewrite app_Znth1 by lia.
    rewrite app_Znth1 by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1)
      (sublist 0 i (make_pal_output best l) ++ Znth i (l ++ 0 :: nil) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (out_len + 1)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    intros k [? ?].
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + unfold make_pal_output.
      rewrite app_Znth1 by lia.
      reflexivity.
    + apply H13.
      lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  rewrite Z.add_0_r.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out len (sublist 0 len (make_pal_output best l))).
    cancel (CharArray.undef_seg out len (out_len + 1)).
  - split_pures;
      try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    intros k0 [? ?].
    rewrite H12 by lia.
    apply H11.
    lia.
Qed.
