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
From SimpleC.EE.CAV.proof_20260622_15310830921_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hrange : 0 <= i < operations_size_pre) by lia.
  specialize (H3 i Hrange).
  assert (Hsum : num + Znth i l 0 = sum (sublist 0 (i + 1) l)).
  {
    rewrite H0.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    lia.
  }
  rewrite Hsum.
  destruct H3.
  entailer!.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply H5. lia.
    + assert (k = i) by lia.
      subst k.
      replace (sum (sublist 0 (i + 1) l)) with (num + Znth i l 0).
      * lia.
      * rewrite H1.
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite sum_app.
        rewrite (sublist_single 0 i l) by lia.
        simpl.
        lia.
  - rewrite H1.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl.
    lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  left.
  split.
  - change (0 = 0).
    reflexivity.
  - split.
    + change (forall k : Z,
        0 <= k < operations_size_pre -> 0 <= sum (sublist 0 (k + 1) l)).
      intros k Hk.
      apply H4.
      lia.
    + exact H8.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  right.
  exists i.
  split.
  - split.
    + split.
      * split.
        { change (1 <> 0). easy. }
        { change (0 <= i). lia. }
      * change (i < operations_size_pre).
        lia.
    + change (sum (sublist 0 (i + 1) l) < 0).
      replace (sum (sublist 0 (i + 1) l)) with (num + Znth i l 0).
      * lia.
      * rewrite H1.
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite sum_app.
        rewrite (sublist_single 0 i l) by lia.
        simpl.
        lia.
  - exact H9.
Qed.
