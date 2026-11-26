Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260628_05051825276_p012_longest Require Import p012_longest_goal.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p012_longest.

Local Open Scope Z_scope.
Local Open Scope sac.

Lemma proof_of_longest_safety_wit_10 : longest_safety_wit_10.
Proof.
  pre_process_default.
  all: lia.
Qed.

Lemma proof_of_longest_safety_wit_11 : longest_safety_wit_11.
Proof.
  pre_process_default.
  all: lia.
Qed.

Lemma proof_of_longest_entail_wit_1 : longest_entail_wit_1.
Proof.
  pre_process_default.
  entailer!.
  unfold longest_prefix_z_12.
  left; lia.
Qed.

Lemma proof_of_longest_entail_wit_2 : longest_entail_wit_2.
Proof.
  right.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  - entailer!.
    destruct PreH4 as [Hlen _].
    rewrite Hlen.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    entailer!.
Qed.

Lemma proof_of_longest_entail_wit_3 : longest_entail_wit_3.
Proof.
  right.
  pre_process_default.
  Exists (row_payload_z_12 (Znth i rows nil)).
  entailer!.
Qed.

Lemma proof_of_longest_entail_wit_4_1 : longest_entail_wit_4_1.
Proof.
  right.
  pre_process_default.
  split.
  - unfold longest_prefix_z_12.
    right.
    destruct PreH4 as [[Hk _] | [Hk [Hidx [Hbest [Hmax Hfirst]]]]].
    + lia.
    + repeat split; try lia.
      * rewrite PreH2. reflexivity.
      * intros j Hj. lia.
      * intros j Hj. lia.
  - pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre strings_size_pre i row_ptr rows).
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth i rows nil)) (Znth i rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    rewrite PreH7 in *.
    simpl in *.
    sep_apply_in H.
Abort
