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
From SimpleC.EE.CAV.verify_20260702_04373513023_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260702_04373513023_p010_make_palindrome.deps.string_bridge.
Require Import SimpleC.EE.CAV.verify_20260702_04373513023_p010_make_palindrome.deps.p010_make_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - entailer!.
    intros k_2 Hk_2.
    destruct (Z_lt_ge_dec k_2 (i - start_pre)) as [Hlt | Hge].
    + apply H11; lia.
    + assert (k_2 = i - start_pre) by lia.
      subst k_2.
      replace (start_pre + (i - start_pre)) with i by lia.
      replace (n_pre - 1 - (i - start_pre)) with j by lia.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      exact H.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - entailer!.
    unfold pal_suffix.
    split; [lia |].
    intros k Hk Hmid.
    rewrite H7.
    eapply H10.
    lia.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - entailer!.
    unfold not; intros Hpal.
    unfold pal_suffix in Hpal.
    destruct Hpal as [_ Hpal].
    rewrite H8 in Hpal.
    assert (Hrange : 0 <= i - start_pre < n_pre - start_pre) by lia.
    assert (Hmid : i - start_pre < n_pre - start_pre - 1 - (i - start_pre)) by lia.
    specialize (Hpal (i - start_pre) Hrange Hmid).
    replace (start_pre + (i - start_pre)) with i in Hpal by lia.
    replace (n_pre - 1 - (i - start_pre)) with j in Hpal by lia.
    match goal with
    | Hneq : Znth i (app l (cons 0 nil)) 0 <> Znth j (app l (cons 0 nil)) 0 |- _ =>
        rewrite app_Znth1 in Hneq by lia;
        rewrite app_Znth1 in Hneq by lia;
        contradiction
    end.
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - entailer!.
    unfold pal_suffix.
    split; [lia |].
    intros k Hk _.
    lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_14 : p010_make_palindrome_safety_wit_14.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl by lia.
  destruct H4 as [[Hbest_lo Hbest_hi] _].
  assert (best <= len) as Hbestle by lia.
  entailer!.
  change (2147483647 ÷ 2) with 1073741823 in H0.
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_15 : p010_make_palindrome_safety_wit_15.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl by lia.
  destruct H4 as [[Hbest_lo Hbest_hi] _].
  assert (best <= len) as Hbestle by lia.
  entailer!.
  change (2147483647 ÷ 2) with 1073741823 in H0.
  lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - entailer!.
    unfold first_pal_suffix.
    destruct H2 as [Hpal_range Hpal_eq].
    split.
    + exact Hpal_range.
    + split.
      * split; [exact Hpal_range | exact Hpal_eq].
      * intros t Ht.
        apply H11; lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_2 : p010_make_palindrome_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - entailer!.
    intros t Ht.
    destruct (Z_lt_ge_dec t i) as [Hlt | Hge].
    + apply H11; lia.
    + assert (t = i) by lia.
      subst t.
      exact H2.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_3 : p010_make_palindrome_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - entailer!.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl by lia.
  assert (Hlen0 : len = 0).
  {
    destruct (Z.eq_dec len 0) as [Heq | Hneq]; [exact Heq |].
    assert (Hpal_last : pal_suffix (len - 1) l).
    {
      unfold pal_suffix.
      split.
      - rewrite Hl; lia.
      - intros k Hk _.
        rewrite Hl in Hk.
        assert (k = 0) by lia.
        subst k.
        rewrite Hl.
        reflexivity.
    }
    specialize (H7 (len - 1)).
    assert (0 <= len - 1 < i) as Hlt by lia.
    specialize (H7 Hlt).
    contradiction.
  }
  assert (best = 0) as Hbest0 by lia.
  subst len best.
  entailer!.
  unfold first_pal_suffix, pal_suffix.
  rewrite Hl.
  repeat split; try lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl.
  {
    pose proof (f_equal (fun z => z - 1) Hlen_arr) as Hlen_arr'.
    replace (Zlength l) with ((fun z => z - 1) (Zlength l + Z.succ 0)) by lia.
    replace len with ((fun z => z - 1) (len + 1)) by lia.
    exact Hlen_arr'.
  }
  split_pure_spatial.
  - rewrite Zsublist_nil by lia.
    rewrite CharArray.full_empty.
    entailer!.
    apply CharArray.undef_full_to_undef_seg.
  - entailer!.
    + destruct H6 as [[_ Hbest_hi] _].
      rewrite Hl in Hbest_hi.
      exact Hbest_hi.
    + destruct H6 as [[Hbest_lo _] _].
      exact Hbest_lo.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl.
  {
    pose proof (f_equal (fun z => z - 1) Hlen_arr) as Hlen_arr'.
    replace (Zlength l) with ((fun z => z - 1) (Zlength l + Z.succ 0)) by lia.
    replace len with ((fun z => z - 1) (len + 1)) by lia.
    exact Hlen_arr'.
  }
  split_pure_spatial.
  - replace (sublist 0 (i + 1) l)
      with (sublist 0 i l ++ Znth i (app l (cons 0 nil)) 0 :: nil).
    2: {
      rewrite (sublist_split 0 (i + 1) i l).
      2: lia.
      2: rewrite Hl; lia.
      rewrite (sublist_single 0 i l).
      2: rewrite Hl; lia.
      rewrite app_Znth1 by (rewrite Hl; lia).
      reflexivity.
    }
    entailer!.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  assert (Zlength l = len) as Hl.
  {
    pose proof (f_equal (fun z => z - 1) Hlen_arr) as Hlen_arr'.
    replace (Zlength l) with ((fun z => z - 1) (Zlength l + Z.succ 0)) by lia.
    replace len with ((fun z => z - 1) (len + 1)) by lia.
    exact Hlen_arr'.
  }
  assert (i = len) by lia.
  subst i.
  split_pure_spatial.
  - replace (len + 0) with len by lia.
    replace (sublist 0 len (make_pal_output best l)) with l.
    2: {
      unfold make_pal_output.
      rewrite <- Hl.
      symmetry.
      apply sublist_app_exact1.
    }
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    replace (sublist 0 len l) with l.
    2: {
      symmetry.
      apply sublist_self.
      symmetry.
      exact Hl.
    }
    cancel (CharArray.full out len l).
    cancel (CharArray.undef_seg out len (out_len + 1)).
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof.
  pre_process.
  entailer!.
  assert (INT_MAX ÷ 2 < INT_MAX) as Hbound.
  { vm_compute. reflexivity. }
  eapply Z.lt_trans; [exact H0 | exact Hbound].
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_arr.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_arr.
  entailer!.
  assert (INT_MAX ÷ 2 < INT_MAX) as Hbound.
  { vm_compute. reflexivity. }
  eapply Z.lt_trans; [exact H0 | exact Hbound].
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_3_pure : p010_make_palindrome_partial_solve_wit_3_pure.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold first_pal_suffix in H2.
  lia.
Qed.
