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
From SimpleC.EE.CAV.verify_20260617_14072127263_p018_how_many_times Require Import p018_how_many_times_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_19 : p018_how_many_times_safety_wit_19.
Proof.
  pre_process.
  assert (Hcount_range : 0 <= count_matches_upto i l sub <= i).
  {
    assert (Hnat : forall fuel, 0 <= count_matches_upto_nat fuel l sub <= Z.of_nat fuel).
    {
      intro fuel.
      induction fuel as [|fuel IH].
      - simpl. lia.
      - simpl.
        destruct IH as [IHlo IHhi].
        destruct (match_at_zb (Z.of_nat fuel) l sub); lia.
    }
    unfold count_matches_upto.
    specialize (Hnat (Z.to_nat i)).
    rewrite Z2Nat.id in Hnat by lia.
    exact Hnat.
  }
  subst ok out.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.
