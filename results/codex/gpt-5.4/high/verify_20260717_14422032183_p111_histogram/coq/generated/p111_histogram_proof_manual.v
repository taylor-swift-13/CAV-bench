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
From SimpleC.EE.CAV.verify_20260717_14422032183_p111_histogram Require Import p111_histogram_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    destruct PreH15 as [_ [_ Hcount]].
    assert (Hidx : 0 <= Znth i (c_string input) 0 < 256) by lia.
    pose proof (Hcount (Znth i (c_string input) 0) Hidx) as Hrange.
    destruct Hrange as [_ Hupper].
    lia.
  - dump_pre_spatial.
    destruct PreH15 as [_ [_ Hcount]].
    assert (Hidx : 0 <= Znth i (c_string input) 0 < 256) by lia.
    pose proof (Hcount (Znth i (c_string input) 0) Hidx) as Hrange.
    destruct Hrange as [Hlower _].
    lia.
Qed.

Lemma proof_of_histogram_safety_wit_17 : histogram_safety_wit_17.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_histogram_safety_wit_18 : histogram_safety_wit_18.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_histogram_safety_wit_19 : histogram_safety_wit_19.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_histogram_safety_wit_20 : histogram_safety_wit_20.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_histogram_safety_wit_21 : histogram_safety_wit_21.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.
