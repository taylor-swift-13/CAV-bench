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
From SimpleC.EE.CAV.verify_20260609_03333810780_p038_decode_cyclic Require Import p038_decode_cyclic_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p038_decode_cyclic.
Local Open Scope sac.

Lemma proof_of_p038_decode_cyclic_safety_wit_3 : p038_decode_cyclic_safety_wit_3.
Proof.
  intros s_pre len l retval retval_2 H HP.
  destruct HP as [Hpure Hspat].
  destruct Hpure as [Hnot0 Hforall].
  destruct Hnot0 as [Ha Hrem1].
  clear Hforall Hrem1.
  destruct Ha as [Hneq Hret2].
  pose proof (proj1 (proj1 (proj1 Hneq))) as Hx.
  destruct Hx as [Hx1 Hx2].
  pose proof (proj2 Hx1) as Hretval.
  rewrite Hretval in *.
  pose proof (proj2 (proj1 (proj1 Hneq))) as Hlen0.
  pose proof (proj2 (proj1 Hneq)) as Hlenmax.
  assert (H3 : 3 <> 0) by discriminate.
  pose proof (Z.mul_quot_le len 3 Hlen0 H3) as Hbounds.
  destruct Hbounds as [Hlow Hup].
  split.
  - eapply Z.le_trans.
    + rewrite Z.mul_comm in Hup.
      exact Hup.
    + exact Hlenmax.
  - eapply Z.le_trans.
    + rewrite Z.mul_comm in Hlow.
      exact Hlow.
    + lia.
Qed.
