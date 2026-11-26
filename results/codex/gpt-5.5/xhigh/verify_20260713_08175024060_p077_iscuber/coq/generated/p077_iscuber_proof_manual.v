Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260713_08175024060_p077_iscuber Require Import p077_iscuber_goal.
From SimpleC.EE.CAV.verify_20260713_08175024060_p077_iscuber Require Import p077_iscuber_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p077_iscuber_entail_wit_2 : p077_iscuber_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  intros k [Hk0 Hklt].
  destruct (Z_lt_ge_dec k i) as [Hki | Hki].
  - apply PreH12; lia.
  - assert (k = i) by lia.
    subst k.
    congruence.
Qed.

Lemma proof_of_p077_iscuber_return_wit_2 : p077_iscuber_return_wit_2.
Proof.
  left.
  pre_process.
  Exists i.
  entailer!.
Qed.
