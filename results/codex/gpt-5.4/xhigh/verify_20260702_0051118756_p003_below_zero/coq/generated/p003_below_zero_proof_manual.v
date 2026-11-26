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
From SimpleC.EE.CAV.verify_20260702_0051118756_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    all: try (dump_pre_spatial; try assumption).
    + rewrite H6.
      assert (Hbounds : INT_MIN <= sum (sublist 0 (i + 1) l) <= INT_MAX) by (apply H3; lia).
      rewrite (sublist_split 0 (i + 1) i l) in Hbounds by lia.
      rewrite sum_app in Hbounds.
      rewrite (sublist_single 0 i l) in Hbounds by lia.
      simpl in Hbounds.
      lia.
    + rewrite H6.
      assert (Hbounds : INT_MIN <= sum (sublist 0 (i + 1) l) <= INT_MAX) by (apply H3; lia).
      rewrite (sublist_split 0 (i + 1) i l) in Hbounds by lia.
      rewrite sum_app in Hbounds.
      rewrite (sublist_single 0 i l) in Hbounds by lia.
      simpl in Hbounds.
      lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_3 : p003_below_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    all: try (dump_pre_spatial; try assumption).
    + rewrite H5.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i l) by lia.
      simpl.
      lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_5 : p003_below_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    all: try (dump_pre_spatial; try assumption).
    intros k_2 Hk.
    assert (k_2 < i \/ k_2 = i) by lia.
    destruct H8 as [Hlt | Heq].
    + apply H7. lia.
    + subst k_2. rewrite <- H6. lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_7 : p003_below_zero_entail_wit_7.
Proof.
  pre_process.
  assert (Hi : i = operations_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (((&( "i" )) # Int |-> operations_size_pre)).
    cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    all: try (dump_pre_spatial; try assumption).
Qed.
