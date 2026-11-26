Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260619_16193029536_p033_sort_third Require Import p033_sort_third_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p033_sort_third.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_p033_sort_third_safety_wit_6 : p033_sort_third_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H8, H3.
    unfold third_count.
    replace (((l_size_pre + 2) ÷ 3) * 3) with
      (3 * ((l_size_pre + 2) ÷ 3)) by lia.
    pose proof (Z.mul_quot_le (l_size_pre + 2) 3 ltac:(lia) ltac:(lia))
      as [_ Hdiv].
    apply Z.lt_le_incl.
    eapply Z.le_lt_trans.
    + exact Hdiv.
    + lia.
  - dump_pre_spatial.
    rewrite H8, H3.
    unfold third_count.
    pose proof (Z.quot_pos (l_size_pre + 2) 3 ltac:(lia) ltac:(lia)).
    lia.
Qed.
