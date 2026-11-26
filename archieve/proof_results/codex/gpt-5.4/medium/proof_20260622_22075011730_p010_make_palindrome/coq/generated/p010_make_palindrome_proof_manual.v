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
From SimpleC.EE.CAV.proof_20260622_22075011730_p010_make_palindrome Require Import p010_make_palindrome_goal.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i - start_pre \/ k = i - start_pre) by lia.
      destruct H16 as [Hlt | Heq].
      * apply H13; lia.
      * subst k.
        replace (start_pre + (i - start_pre)) with i by lia.
        replace (n_pre - 1 - (i - start_pre)) with j by lia.
        exact H.
Qed. 

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + reflexivity.
    + dump_pre_spatial.
      unfold pal_suffix.
      split; [lia|].
      intros k Hk.
      assert (k < i - start_pre) by lia.
      replace (start_pre + k) with (start_pre + k) by lia.
      replace (n_pre - 1 - k) with (n_pre - 1 - k) by lia.
      apply H12; lia.
Qed. 

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + reflexivity.
    + dump_pre_spatial.
      unfold not, pal_suffix.
      intros [_ Hpal].
      assert (Hrange : 0 <= i - start_pre < n_pre - start_pre) by lia.
      assert (Hmid : i - start_pre < n_pre - start_pre - 1 - (i - start_pre)) by lia.
      specialize (Hpal (i - start_pre)).
      replace (start_pre + (i - start_pre)) with i in Hpal by lia.
      replace (n_pre - 1 - (i - start_pre)) with j in Hpal by lia.
      specialize (Hpal Hrange Hmid).
      contradiction.
Qed. 

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + reflexivity.
    + dump_pre_spatial.
      unfold pal_suffix.
      split; [lia|].
      intros k Hk.
      lia.
Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof.
  pre_process.
  entailer!.
  lia.
Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_16 : p010_make_palindrome_safety_wit_16.
Proof.
  pre_process.
  entailer!.
  lia.
Qed. 

Lemma proof_of_p010_make_palindrome_safety_wit_18 : p010_make_palindrome_safety_wit_18.
Proof.
  pre_process.
  entailer!.
  lia.
Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial.
      intros t Ht.
      assert (t < i \/ t = i) by lia.
      destruct H19 as [Hlt | Heq].
      * apply H17. lia.
      * subst t. exact H2.
Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_3_2 : p010_make_palindrome_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth i (l ++ 0 :: nil) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (out_l_2 ++ Znth i (l ++ 0 :: nil) 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (out_len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H1.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite app_length; simpl. lia.
    + dump_pre_spatial.
      intros p Hp.
      assert (p < i \/ p = i) by lia.
      destruct H17 as [Hlt | Heq].
      * rewrite Znth_app1 by lia. apply H14. lia.
      * subst p.
        rewrite Znth_app2 by lia.
        replace (Zlength out_l_2) with i by lia.
        replace (i - i) with 0 by lia.
        simpl.
        apply H6.
        split; lia.
    + dump_pre_spatial.
      intros p Hp.
      assert (p < i \/ p = i) by lia.
      destruct H17 as [Hlt | Heq].
      * rewrite Znth_app1 by lia. apply H15. lia.
      * subst p.
        rewrite Znth_app2 by lia.
        replace (Zlength out_l_2) with i by lia.
        replace (i - i) with 0 by lia.
        simpl.
        rewrite Znth_app1 by lia.
        reflexivity.
Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    replace (len + 0) with len by lia.
    cancel (CharArray.full out len out_l_2).
    replace (len + 0) with len by lia.
    cancel (CharArray.undef_seg out len (out_len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + reflexivity.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      intros p Hp. apply H14. lia.
    + dump_pre_spatial.
      intros p Hp. apply H15. lia.
    + dump_pre_spatial.
      intros p Hp. exfalso. lia.
Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof.
  pre_process.
  Exists (out_l_2 ++ Znth (best - 1 - k) (l ++ 0 :: nil) 0 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + k + 1)
              (out_l_2 ++ Znth (best - 1 - k) (l ++ 0 :: nil) 0 :: nil)).
    cancel (CharArray.undef_seg out (len + k + 1) (out_len + 1)).
  - split_pures.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite app_length; simpl. lia.
    + dump_pre_spatial.
      intros p Hp.
      assert (p < len + k \/ p = len + k) by lia.
      destruct H19 as [Hlt | Heq].
      * rewrite Znth_app1 by lia. apply H16. lia.
      * subst p.
        rewrite Znth_app2 by lia.
        replace (Zlength out_l_2) with (len + k) by lia.
        replace (len + k - (len + k)) with 0 by lia.
        simpl.
        apply H8.
        split.
        { lia. }
        { rewrite H19. lia. }
    + dump_pre_spatial.
      intros p Hp.
      destruct (Z_lt_ge_dec p len) as [Hlt | Hge].
      * rewrite Znth_app1 by lia. apply H17. lia.
      * rewrite Znth_app2 by lia.
        replace (Zlength out_l_2) with (len + k) by lia.
        assert (p - (len + k) = 0) by lia.
        rewrite H20. simpl.
        rewrite Znth_app1 by lia.
        reflexivity.
Qed. 

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (out_len + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
Qed. 

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof.
  pre_process.
  entailer!.
  lia.
Qed. 

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
  lia.
Qed. 
