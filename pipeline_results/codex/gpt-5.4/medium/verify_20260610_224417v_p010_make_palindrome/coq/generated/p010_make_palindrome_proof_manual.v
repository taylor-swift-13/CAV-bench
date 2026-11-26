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
From SimpleC.EE.CAV.verify_20260610_224417v_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hl : Zlength l = n_pre).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      intros k Hk Hdone.
      destruct Hdone as [Hlt | Hgt].
      * destruct (Z_lt_ge_dec (start_pre + k) i) as [Hold | Hnew].
        -- apply H9; lia.
        -- assert (start_pre + k = i) by lia.
           subst i.
           rewrite app_Znth1 in H by (rewrite Hl; lia).
           rewrite app_Znth1 in H by (rewrite Hl; lia).
           replace (n_pre - 1 - k) with j by lia.
           exact H.
      * destruct (Z_lt_ge_dec j (start_pre + k)) as [Hold | Hnew].
        -- apply H9; lia.
        -- assert (start_pre + k = j) by lia.
           subst j.
           rewrite app_Znth1 in H by (rewrite Hl; lia).
           rewrite app_Znth1 in H by (rewrite Hl; lia).
           replace (n_pre - 1 - k) with i by lia.
           symmetry.
           exact H.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hl : Zlength l = n_pre).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  Right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros _ k Hk.
      destruct (Z_lt_ge_dec (start_pre + k) i) as [Hleft | Hnotleft].
      * apply H8; lia.
      * destruct (Z_lt_ge_dec j (start_pre + k)) as [Hright | Hnotright].
        -- apply H8; lia.
        -- assert (start_pre + k = i) by lia.
           assert (i = j) by lia.
           subst i j.
           replace (n_pre - 1 - k) with (start_pre + k) by lia.
           reflexivity.
    + dump_pre_spatial.
      intros Hfalse.
      lia.
    + dump_pre_spatial.
      lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hl : Zlength l = n_pre).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros Hfalse.
      lia.
    + dump_pre_spatial.
      intros _.
      exists (i - start_pre).
      split.
      * lia.
      * rewrite app_Znth1 in H by (rewrite Hl; lia).
        rewrite app_Znth1 in H by (rewrite Hl; lia).
        replace (start_pre + (i - start_pre)) with i by lia.
        replace (n_pre - 1 - (i - start_pre)) with j by lia.
        exact H.
    + dump_pre_spatial.
      lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros _ k Hk.
      lia.
    + dump_pre_spatial.
      intros Hfalse.
      lia.
    + dump_pre_spatial.
      lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2 : p010_make_palindrome_entail_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4_1 : p010_make_palindrome_entail_wit_4_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4_2 : p010_make_palindrome_entail_wit_4_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5_1 : p010_make_palindrome_entail_wit_5_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5_2 : p010_make_palindrome_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval ((n + best) + 1)).
  change (sublist 0 0 l) with (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg retval 0 ((n + best) + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_8 : p010_make_palindrome_entail_wit_8.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hl : Zlength l = n).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  replace (sublist 0 (i + 1) l)
    with (sublist 0 i l ++ Znth i (app l (cons 0 nil)) 0 :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite app_Znth1 by (rewrite Hl; lia).
    reflexivity.
  }
  entailer!.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_9 : p010_make_palindrome_entail_wit_9.
Proof.
  pre_process.
  replace (n + 0) with n by lia.
  rewrite Z.add_0_r.
  change (sublist 0 0 (rev (sublist 0 best l))) with (@nil Z).
  rewrite app_nil_r.
  split_pure_spatial.
  - cancel (((& "i")) # Int |-> i).
    cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out n (sublist 0 n l)).
    cancel (CharArray.undef_seg out n (out_len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_10 : p010_make_palindrome_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_11 : p010_make_palindrome_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof. Admitted. 
