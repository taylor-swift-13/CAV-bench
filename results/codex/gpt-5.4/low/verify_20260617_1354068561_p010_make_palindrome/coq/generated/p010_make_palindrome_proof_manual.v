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
From SimpleC.EE.CAV.verify_20260617_1354068561_p010_make_palindrome Require Import p010_make_palindrome_goal.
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
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intros k Hk.
    assert (Hcase : k < i - start_pre \/ k = i - start_pre) by lia.
    destruct Hcase as [Hlt | Heq].
    + apply H12; lia.
    + subst k.
      replace (start_pre + (i - start_pre)) with i by lia.
      replace (n_pre - 1 - (i - start_pre)) with j by lia.
      assumption.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold pal_suffix.
    split; [lia|].
    intros k Hrange Hmid.
    assert (k < i - start_pre) by lia.
    replace (start_pre + k) with (start_pre + k) by lia.
    replace (n_pre - 1 - k) with (n_pre - 1 - k) by lia.
    apply H12; lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intro Hpal.
    unfold pal_suffix in Hpal.
    destruct Hpal as [_ Hpal].
    assert (Hk1 : 0 <= i - start_pre < n_pre - start_pre) by lia.
    assert (Hk2 : i - start_pre < n_pre - start_pre - 1 - (i - start_pre)) by lia.
    specialize (Hpal (i - start_pre) Hk1 Hk2).
    replace (start_pre + (i - start_pre)) with i in Hpal by lia.
    replace (n_pre - 1 - (i - start_pre)) with j in Hpal by lia.
    contradiction.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold pal_suffix.
    split; [lia|].
    intros k Hk _.
    lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_17 : p010_make_palindrome_safety_wit_17.
Proof. pre_process; lia. Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Proof. pre_process; lia. Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Proof.
  pre_process.
  exfalso.
  unfold first_pal_suffix in H13.
  destruct H13 as [_ [Hpal Hmin]].
  specialize (Hmin i).
  contradiction H4.
  split; [lia|exact H3].
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof.
  pre_process.
  left.
  Exists i.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold first_pal_suffix.
    repeat split; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_3 : p010_make_palindrome_entail_wit_2_3.
Proof.
  pre_process.
  right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intros t Ht.
    destruct (Z.eq_dec t i) as [-> | Hneq].
    + exact H1.
    + apply H8; lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hlen0 : len = 0).
  {
    unfold first_pal_suffix in H10.
    destruct H10 as [_ [_ Hmin]].
    destruct (Z.eq_dec len 0) as [->|Hnz]; auto.
    exfalso.
    specialize (Hmin (len - 1)).
    assert (0 <= len - 1 < len) by lia.
    apply Hmin in H; clear Hmin.
    apply H.
    unfold pal_suffix.
    split; [lia|].
    intros k Hk _.
    lia.
  }
  subst len.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (0 + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold first_pal_suffix.
    repeat split; try lia.
    unfold pal_suffix.
    split; [lia|].
    intros t Ht.
    lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hlen0 : len = 0).
  {
    destruct (Z.eq_dec len 0) as [->|Hnz]; auto.
    exfalso.
    specialize (H8 (len - 1)).
    assert (0 <= len - 1 < i) by lia.
    apply H8 in H.
    apply H.
    unfold pal_suffix.
    split; [lia|].
    intros k Hk _.
    lia.
  }
  subst len.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (0 + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold first_pal_suffix.
    repeat split; try lia.
    unfold pal_suffix.
    split; [lia|].
    intros t Ht.
    lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_3 : p010_make_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + best + 1)).
  change (sublist 0 0 l) with (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + best + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof.
  pre_process.
  replace (sublist 0 (i + 1) l)
    with (sublist 0 i l ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite app_Znth1 by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1)
      (sublist 0 i l ++ Znth i (app l (cons 0 nil)) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (out_len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  rewrite (sublist_self l len) by lia.
  change (rev (sublist 0 0 l)) with (@nil Z).
  rewrite app_nil_r.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out len l).
    cancel (CharArray.undef_seg out len (out_len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof.
  pre_process.
  replace (rev (sublist 0 (k + 1) l))
    with (rev (sublist 0 k l) ++ Znth (best - 1 - k) (app l (cons 0 nil)) 0 :: nil).
  2: {
    rewrite (sublist_split 0 (k + 1) k l) by lia.
    rewrite (sublist_single 0 k l) by lia.
    rewrite rev_app_distr; simpl.
    rewrite app_nil_r.
    rewrite app_Znth1 by lia.
    replace (k - 0) with k by lia.
    rewrite <- app_assoc.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + (k + 1))
      (app l (rev (sublist 0 k l) ++ Znth (best - 1 - k) (app l (cons 0 nil)) 0 :: nil))).
    cancel (CharArray.undef_seg out (len + (k + 1)) (out_len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_8 : p010_make_palindrome_entail_wit_8.
Proof.
  pre_process.
  assert (Hk : k = best) by lia.
  subst k.
  Exists (app l (rev (sublist 0 best l))), len.
  rewrite (CharArray.undef_seg_empty out (out_len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    replace (Zlength (app l (rev (sublist 0 best l))) + 1) with (out_len + 1) by
      (rewrite Zlength_app, Zlength_rev, Zlength_sublist by lia; lia).
    cancel (CharArray.full out (out_len + 1)
      (app (app l (rev (sublist 0 best l))) (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof. pre_process; split_pures; dump_pre_spatial; lia || assumption. Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof. pre_process; split_pures; dump_pre_spatial; lia || assumption. Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Proof. pre_process; lia. Qed.
