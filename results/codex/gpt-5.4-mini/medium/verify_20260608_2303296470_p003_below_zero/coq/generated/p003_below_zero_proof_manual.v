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
From SimpleC.EE.CAV.verify_20260608_2303296470_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  unfold p003_below_zero_entail_wit_1.
  intros.
  Intros.
  entailer!.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  unfold p003_below_zero_entail_wit_2.
  intros.
  Intros.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  { rewrite H5.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    unfold sum; simpl; lia.
  }
  rewrite Hsum.
  entailer!.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_3 : p003_below_zero_entail_wit_3.
Proof.
  unfold p003_below_zero_entail_wit_3.
  intros.
  Intros.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  { rewrite H5.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    unfold sum; simpl; lia.
  }
  rewrite Hsum.
  split_pures.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - intros k [Hk Hlt].
    apply H7; lia.
  - intros k_2 [Hk Hlt].
    destruct (Z_lt_dec k_2 i) as [Hki|Hki].
    + apply H8; lia.
    + assert (k_2 = i) by lia.
      subst k_2.
      rewrite <- Hsum.
      lia.
  - dump_pre_spatial.
    entailer!.
Qed.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  unfold p003_below_zero_safety_wit_3.
  intros.
  Intros.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hsum : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  { rewrite H5.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    unfold sum; simpl; lia.
  }
  rewrite Hsum.
  split_pures.
  - specialize (H7 i ltac:(split; lia)).
    lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  unfold p003_below_zero_return_wit_1.
  intros.
  Intros.
  left.
  entailer!.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  unfold p003_below_zero_return_wit_2.
  intros.
  Intros.
  right.
  exists i.
  entailer!.
Qed.
