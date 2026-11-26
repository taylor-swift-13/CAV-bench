Require Import Coq.ZArith.ZArith.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Import naive_C_Rules.
Local Open Scope sac.

Lemma test : forall x m, 0 <= m ->
  CharArray.undef_full x m |-- CharArray.seg x 0 0 nil ** CharArray.undef_seg x 0 m.
Proof.
  intros x m Hm.
  unfold CharArray.undef_full, CharArray.seg, CharArray.undef_seg.
  unfold store_undef_array, store_array.
  replace (Z.to_nat (m - 0)) with (Z.to_nat m) by lia.
  simpl.
  entailer!.
Qed.
