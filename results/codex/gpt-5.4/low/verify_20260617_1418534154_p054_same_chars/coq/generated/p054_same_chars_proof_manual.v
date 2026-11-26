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
From SimpleC.EE.CAV.verify_20260617_1418534154_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
    cancel.
    cancel.
  - split_pures.
    + lia.
    + lia.
    + unfold same_chars_prefix, char_in.
      intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures; auto.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  destruct (Z.eq_dec k i).
  - subst; auto.
  - apply H4; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_all.
  split.
  - assumption.
  - unfold same_chars_prefix, char_in.
    intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_5 : p054_same_chars_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures; auto.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_6 : p054_same_chars_entail_wit_6.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  destruct (Z.eq_dec k i).
  - subst; auto.
  - apply H5; lia.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures; auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures; auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel.
  - split_pures; auto.
Qed.
