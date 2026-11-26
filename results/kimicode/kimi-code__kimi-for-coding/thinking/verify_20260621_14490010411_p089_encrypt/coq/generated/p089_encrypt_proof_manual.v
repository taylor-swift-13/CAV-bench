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
From SimpleC.EE.CAV.verify_20260621_14490010411_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260621_14490010411_p089_encrypt.deps Require Import p089_encrypt.
Local Close Scope char_scope.
From SimpleC.EE.CAV.verify_20260621_14490010411_p089_encrypt.deps Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  pre_process.
  assert (Hin : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  rewrite Hin.
  assert (Hlower : lower_char (Znth i l 0)).
  { apply problem_89_pre_lower_char; auto; lia. }
  split_pures.
  - dump_pre_spatial.
    assert (Hmod : 0 <= Z.rem (Znth i l 0 + 4 - 97) 26 < 26).
    { apply rem_bound_nonneg; unfold lower_char in Hlower; lia. }
    lia.
  - dump_pre_spatial.
    assert (Hmod : 0 <= Z.rem (Znth i l 0 + 4 - 97) 26 < 26).
    { apply rem_bound_nonneg; unfold lower_char in Hlower; lia. }
    lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  assert (Hin : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  rewrite Hin.
  assert (Hrange : 0 <= Znth i l 0 < 256) by (apply H6; lia).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  assert (Hin : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  rewrite Hin.
  assert (Hrange : 0 <= Znth i l 0 < 256) by (apply H6; lia).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  rewrite H1.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> len).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    rewrite (CharArray.seg_empty retval 0 0).
    entailer!.
  - entailer!.
Qed.

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  assert (Hin : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | lia]. }
  assert (Hlower : lower_char (Znth i l 0)).
  { apply problem_89_pre_lower_char; auto; lia. }
  assert (Hw : signed_last_nbits ((Znth i (l ++ 0 :: nil) 0 + 4 - 97) % 26 + 97) 8 = encrypt_char (Znth i l 0)).
  { rewrite Hin. apply signed_last_nbits_encrypt_char. apply Hlower. }
  Exists (out_prefix_2 ++ encrypt_char (Znth i l 0) :: nil).
  rewrite Hw.
  assert (Hpure : Zlength (out_prefix_2 ++ encrypt_char (Znth i l 0) :: nil) = i + 1 /\
    forall k, 0 <= k < i + 1 -> Znth k (out_prefix_2 ++ encrypt_char (Znth i l 0) :: nil) 0 = encrypt_char (Znth k l 0)).
  { split.
    - rewrite Zlength_app_cons. rewrite H9. lia.
    - intros k Hk. destruct (Z_lt_le_dec k i) as [Hk_i | Hk_eq_i].
      + rewrite app_Znth1 by lia. rewrite H10 by lia. reflexivity.
      + assert (k = i) by lia. subst. rewrite app_Znth2 by lia. simpl. rewrite Zminus_diag. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.seg out 0 (i + 1) (out_prefix_2 ++ encrypt_char (Znth i l 0) :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - entailer!.
Qed.

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (Hilen : i = len) by lia.
  assert (HZlen : Zlength out_prefix = len) by lia.
  assert (Hspec : problem_89_spec l out_prefix).
  { apply (problem_89_spec_from_encrypt l out_prefix).
    - exact H7.
    - exact H6.
    - rewrite H5. exact HZlen.
    - intros k Hk. apply H10; lia. }
  Exists out_prefix.
  rewrite Hilen.
  entailer!.
  - sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (out_prefix ++ 0 :: nil)).
    rewrite (CharArray.undef_seg_empty out (len + 1)).
    replace (out + 0 * sizeof (CHAR)) with out by (rewrite Z.mul_0_l, Z.add_0_r; reflexivity).
    replace (len + 1 - 0) with (len + 1) by lia.
    cancel (CharArray.full out (len + 1) (out_prefix ++ 0 :: nil)).
    entailer!.
  - rewrite Hilen in H10.
    intros k_2 Hk_2. specialize (H10 k_2 Hk_2). rewrite H10.
    apply encrypt_char_nonzero. apply problem_89_pre_lower_char; auto. lia.
Qed.
