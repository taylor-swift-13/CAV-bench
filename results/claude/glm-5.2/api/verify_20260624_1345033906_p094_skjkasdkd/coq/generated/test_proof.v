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
From SimpleC.EE.CAV.verify_20260624_1345033906_p094_skjkasdkd Require Import p094_skjkasdkd_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p094_skjkasdkd.
Local Open Scope sac.

Lemma test_safety_wit_10 : p094_skjkasdkd_safety_wit_10.
Proof.
  pre_process.
  unfold prime_scan_state in H10.
  destruct H10 as [Hx [Hj [Hprime_val [H_no_div H_has_div]]]].
  destruct Hx as [Hx1 Hx2].
  destruct Hj as [Hj1 Hj2b].
  split_pures.
  - dump_pre_spatial.
    assert (Hjne0 : j <> 0) by lia.
    pose proof (Z.div_mod x j Hjne0) as Hdiv.
    assert (Hmod : 0 <= x mod j) by (apply Z.mod_pos_bound; lia).
    nia.
  - dump_pre_spatial. lia.
Qed.
