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
From SimpleC.EE.CAV.verify_20260702_06074628553_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 48 out_full_2)).
  Intros.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
  Intros.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
  Intros.
  Left.
  Exists (replace_Znth i 48 out_full_2).
  entailer!.
  assert (Hout_len : Zlength out_full_2 = na + 1).
  { rewrite <- (Zlength_replace_Znth out_full_2 i 48). exact H15. }
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - assert (Hi_eq : Znth i l1 0 = Znth i l2 0).
    {
      assert (Hl1_len : Zlength l1 = na).
      { rewrite Zlength_app in H16. change (Zlength (0 :: nil)) with 1 in H16. lia. }
      assert (Hl2_len : Zlength l2 = nb).
      { rewrite Zlength_app in H17. change (Zlength (0 :: nil)) with 1 in H17. lia. }
      rewrite app_Znth1 in H by (rewrite Hl1_len; lia).
      rewrite app_Znth1 in H by (rewrite Hl2_len; lia).
      exact H.
    }
    left.
    split; [exact Hi_eq |].
    rewrite Znth_replace_Znth_Same.
    2: { rewrite Hout_len; lia. }
    reflexivity.
  - pose proof (H14 k ltac:(lia)) as Hcase.
    destruct Hcase as [[Heqk Houtk] | [Hneqk Houtk]].
    + left.
      split; [exact Heqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
    + right.
      split; [exact Hneqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 48 out_full_2)).
  Intros.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
  Intros.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
  Intros.
  Right.
  Exists (replace_Znth i 48 out_full_2).
  entailer!.
  assert (Hout_len : Zlength out_full_2 = nb + 1).
  { rewrite <- (Zlength_replace_Znth out_full_2 i 48). exact H15. }
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - assert (Hi_eq : Znth i l1 0 = Znth i l2 0).
    {
      assert (Hl1_len : Zlength l1 = na).
      { rewrite Zlength_app in H16. change (Zlength (0 :: nil)) with 1 in H16. lia. }
      assert (Hl2_len : Zlength l2 = nb).
      { rewrite Zlength_app in H17. change (Zlength (0 :: nil)) with 1 in H17. lia. }
      rewrite app_Znth1 in H by (rewrite Hl1_len; lia).
      rewrite app_Znth1 in H by (rewrite Hl2_len; lia).
      exact H.
    }
    left.
    split; [exact Hi_eq |].
    rewrite Znth_replace_Znth_Same.
    2: { rewrite Hout_len; lia. }
    reflexivity.
  - pose proof (H14 k ltac:(lia)) as Hcase.
    destruct Hcase as [[Heqk Houtk] | [Hneqk Houtk]].
    + left.
      split; [exact Heqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
    + right.
      split; [exact Hneqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth i 49 out_full_2)).
  Intros.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
  Intros.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
  Intros.
  Left.
  Exists (replace_Znth i 49 out_full_2).
  entailer!.
  assert (Hout_len : Zlength out_full_2 = na + 1).
  { rewrite <- (Zlength_replace_Znth out_full_2 i 49). exact H15. }
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - assert (Hi_neq : Znth i l1 0 <> Znth i l2 0).
    {
      assert (Hl1_len : Zlength l1 = na).
      { rewrite Zlength_app in H16. change (Zlength (0 :: nil)) with 1 in H16. lia. }
      assert (Hl2_len : Zlength l2 = nb).
      { rewrite Zlength_app in H17. change (Zlength (0 :: nil)) with 1 in H17. lia. }
      rewrite app_Znth1 in H by (rewrite Hl1_len; lia).
      rewrite app_Znth1 in H by (rewrite Hl2_len; lia).
      exact H.
    }
    right.
    split; [exact Hi_neq |].
    rewrite Znth_replace_Znth_Same.
    2: { rewrite Hout_len; lia. }
    reflexivity.
  - pose proof (H14 k ltac:(lia)) as Hcase.
    destruct Hcase as [[Heqk Houtk] | [Hneqk Houtk]].
    + left.
      split; [exact Heqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
    + right.
      split; [exact Hneqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth i 49 out_full_2)).
  Intros.
  prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
  Intros.
  prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
  Intros.
  Right.
  Exists (replace_Znth i 49 out_full_2).
  entailer!.
  assert (Hout_len : Zlength out_full_2 = nb + 1).
  { rewrite <- (Zlength_replace_Znth out_full_2 i 49). exact H15. }
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - assert (Hi_neq : Znth i l1 0 <> Znth i l2 0).
    {
      assert (Hl1_len : Zlength l1 = na).
      { rewrite Zlength_app in H16. change (Zlength (0 :: nil)) with 1 in H16. lia. }
      assert (Hl2_len : Zlength l2 = nb).
      { rewrite Zlength_app in H17. change (Zlength (0 :: nil)) with 1 in H17. lia. }
      rewrite app_Znth1 in H by (rewrite Hl1_len; lia).
      rewrite app_Znth1 in H by (rewrite Hl2_len; lia).
      exact H.
    }
    right.
    split; [exact Hi_neq |].
    rewrite Znth_replace_Znth_Same.
    2: { rewrite Hout_len; lia. }
    reflexivity.
  - pose proof (H14 k ltac:(lia)) as Hcase.
    destruct Hcase as [[Heqk Houtk] | [Hneqk Houtk]].
    + left.
      split; [exact Heqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
    + right.
      split; [exact Hneqk |].
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { congruence. }
      exact Houtk.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  subst i.
  prop_apply (CharArray.full_Zlength output (nb + 1) (replace_Znth nb 0 out_full)).
  Intros.
  destruct (Z_lt_ge_dec nb na) as [Hlt | Hge].
  - Left.
    Exists (sublist 0 nb (replace_Znth nb 0 out_full)).
    Exists nb.
    entailer!.
    + assert (Heq_list :
          replace_Znth nb 0 out_full =
          sublist 0 nb (replace_Znth nb 0 out_full) ++ 0 :: nil).
      {
        assert (Hout_len : Zlength out_full = nb + 1).
        { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
        rewrite <- (sublist_self (replace_Znth nb 0 out_full) (nb + 1)) at 1
          by exact (eq_sym H14).
        rewrite (sublist_split 0 (nb + 1) nb (replace_Znth nb 0 out_full)) by lia.
        rewrite (sublist_single 0 nb (replace_Znth nb 0 out_full)) by lia.
        rewrite Znth_replace_Znth_Same.
        2: { rewrite Hout_len; lia. }
        reflexivity.
      }
      rewrite <- Heq_list.
      cancel.
    + intros k Hk.
      assert (Hout_len : Zlength out_full = nb + 1).
      { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
      rewrite Znth_sublist0 by lia.
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { lia. }
      exact (H13 k Hk).
    + intros k Hk.
      assert (Hout_len : Zlength out_full = nb + 1).
      { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
      rewrite Znth_sublist0 by lia.
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { lia. }
      destruct (H13 k Hk) as [[_ Houtk] | [_ Houtk]];
        rewrite Houtk; discriminate.
  - assert (Hnaeq : na = nb) by lia.
    subst na.
    Right.
    Exists (sublist 0 nb (replace_Znth nb 0 out_full)).
    Exists nb.
    entailer!.
    + assert (Heq_list :
          replace_Znth nb 0 out_full =
          sublist 0 nb (replace_Znth nb 0 out_full) ++ 0 :: nil).
      {
        assert (Hout_len : Zlength out_full = nb + 1).
        { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
        rewrite <- (sublist_self (replace_Znth nb 0 out_full) (nb + 1)) at 1
          by exact (eq_sym H14).
        rewrite (sublist_split 0 (nb + 1) nb (replace_Znth nb 0 out_full)) by lia.
        rewrite (sublist_single 0 nb (replace_Znth nb 0 out_full)) by lia.
        rewrite Znth_replace_Znth_Same.
        2: { rewrite Hout_len; lia. }
        reflexivity.
      }
      rewrite <- Heq_list.
      cancel.
    + intros k Hk.
      assert (Hout_len : Zlength out_full = nb + 1).
      { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
      rewrite Znth_sublist0 by lia.
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { lia. }
      exact (H13 k Hk).
    + intros k Hk.
      assert (Hout_len : Zlength out_full = nb + 1).
      { rewrite <- (Zlength_replace_Znth out_full nb 0). exact H14. }
      rewrite Znth_sublist0 by lia.
      rewrite Znth_replace_Znth_Diff.
      2: { rewrite Hout_len; lia. }
      2: { rewrite Hout_len; lia. }
      2: { lia. }
      destruct (H13 k Hk) as [[_ Houtk] | [_ Houtk]];
        rewrite Houtk; discriminate.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  subst i.
  prop_apply (CharArray.full_Zlength output (na + 1) (replace_Znth na 0 out_full)).
  Intros.
  Right.
  Exists (sublist 0 na (replace_Znth na 0 out_full)).
  Exists na.
  entailer!.
  - assert (Heq_list :
        replace_Znth na 0 out_full =
        sublist 0 na (replace_Znth na 0 out_full) ++ 0 :: nil).
    {
      assert (Hout_len : Zlength out_full = na + 1).
      { rewrite <- (Zlength_replace_Znth out_full na 0). exact H14. }
      rewrite <- (sublist_self (replace_Znth na 0 out_full) (na + 1)) at 1
        by exact (eq_sym H14).
      rewrite (sublist_split 0 (na + 1) na (replace_Znth na 0 out_full)) by lia.
      rewrite (sublist_single 0 na (replace_Znth na 0 out_full)) by lia.
      rewrite Znth_replace_Znth_Same.
      2: { rewrite Hout_len; lia. }
      reflexivity.
    }
    rewrite <- Heq_list.
    cancel.
  - intros k Hk.
    assert (Hout_len : Zlength out_full = na + 1).
    { rewrite <- (Zlength_replace_Znth out_full na 0). exact H14. }
    rewrite Znth_sublist0 by lia.
    rewrite Znth_replace_Znth_Diff.
    2: { rewrite Hout_len; lia. }
    2: { rewrite Hout_len; lia. }
    2: { lia. }
    exact (H13 k Hk).
  - intros k Hk.
    assert (Hout_len : Zlength out_full = na + 1).
    { rewrite <- (Zlength_replace_Znth out_full na 0). exact H14. }
    rewrite Znth_sublist0 by lia.
    rewrite Znth_replace_Znth_Diff.
    2: { rewrite Hout_len; lia. }
    2: { rewrite Hout_len; lia. }
    2: { lia. }
    destruct (H13 k Hk) as [[_ Houtk] | [_ Houtk]];
      rewrite Houtk; discriminate.
Qed.
