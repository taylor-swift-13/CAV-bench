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
From SimpleC.EE.CAV.verify_20260613_15593415361_p063_fibfib Require Import p063_fibfib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p063_fibfib.
Local Open Scope sac.

Lemma proof_of_p063_fibfib_safety_wit_11 : p063_fibfib_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi : 3 <= i <= n_pre) by lia.
    pose proof (fibfib_step_int_range n_pre i Hi) as Hrange.
    destruct Hrange as [_ Habc].
    subst a b c.
    lia.
  - dump_pre_spatial.
    assert (Hi : 3 <= i <= n_pre) by lia.
    pose proof (fibfib_step_int_range n_pre i Hi) as Hrange.
    destruct Hrange as [_ Habc].
    subst a b c.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi : 3 <= i <= n_pre) by lia.
    pose proof (fibfib_step_int_range n_pre i Hi) as Hrange.
    destruct Hrange as [Hab _].
    subst a b c.
    lia.
  - dump_pre_spatial.
    assert (Hi : 3 <= i <= n_pre) by lia.
    pose proof (fibfib_step_int_range n_pre i Hi) as Hrange.
    destruct Hrange as [Hab _].
    subst a b c.
    lia.
Qed.
