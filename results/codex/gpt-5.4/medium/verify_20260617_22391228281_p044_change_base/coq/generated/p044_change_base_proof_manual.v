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
From SimpleC.EE.CAV.verify_20260617_22391228281_p044_change_base Require Import p044_change_base_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p044_change_base.
Local Open Scope sac.

Lemma proof_of_p044_change_base_safety_wit_25 : p044_change_base_safety_wit_25.
Proof.
  pre_process.
  remember (x mod base_pre) as r.
  assert (Hmod : 0 <= r < base_pre).
  { subst r. apply Z.mod_pos_bound; lia. }
  destruct Hmod as [Hmod_lo Hmod_hi].
  split.
  - unfold coq_prop.
    clear m H12.
    assert (Hr8 : r <= 8) by lia.
    subst r.
    assert (Hhi : (48 + (x % base_pre) <= INT_MAX)%Z) by nia.
    exact Hhi.
  - unfold coq_prop.
    clear m H12.
    subst r.
    assert (Hlo : (INT_MIN <= 48 + (x % base_pre))%Z) by nia.
    exact Hlo.
Qed.
