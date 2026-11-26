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
From SimpleC.EE.CAV.verify_20260617_14305221968_p063_fibfib Require Import p063_fibfib_goal.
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
    unfold fibfib_step_int_range in H8.
    assert (3 <= i <= n_pre) by lia.
    specialize (H8 i H9).
    destruct H8 as [_ Hsum].
    subst a b c.
    lia.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H8.
    assert (3 <= i <= n_pre) by lia.
    specialize (H8 i H9).
    destruct H8 as [_ Hsum].
    subst a b c.
    lia.
Qed.

Lemma proof_of_p063_fibfib_safety_wit_12 : p063_fibfib_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H8.
    assert (3 <= i <= n_pre) by lia.
    specialize (H8 i H9).
    destruct H8 as [Hsum _].
    subst a b c.
    lia.
  - dump_pre_spatial.
    unfold fibfib_step_int_range in H8.
    assert (3 <= i <= n_pre) by lia.
    specialize (H8 i H9).
    destruct H8 as [Hsum _].
    subst a b c.
    lia.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_1 : p063_fibfib_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p063_fibfib_entail_wit_2 : p063_fibfib_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "next")) (a + b + c)).
    cancel (&( "next") # Int |->_).
  - subst a b c.
    replace (i + 1 - 1) with i by lia.
    pose proof (fibfib_step i) as Hstep.
    specialize (Hstep ltac:(lia)).
    lia.
  - subst c.
    replace (i + 1 - 2) with (i - 1) by lia.
    reflexivity.
  - subst b.
    replace (i + 1 - 3) with (i - 2) by lia.
    reflexivity.
Qed.

Lemma proof_of_p063_fibfib_return_wit_1 : p063_fibfib_return_wit_1.
Proof.
  intros n_pre c b a i.
  repeat (split_pure_spatial || split_pures).
  - entailer!.
  - Intros_p Hi_gt.
    Intros_p Hn0.
    Intros_p Hn100.
    Intros_p Hi3.
    Intros_p Hip1.
    Intros_p Ha.
    Intros_p Hb.
    Intros_p Hc.
    Intros_p Hpre.
    Intros_p Hrange.
    unfold problem_63_spec.
    split.
    + unfold problem_63_pre in Hpre. lia.
    + assert (i = n_pre + 1) by lia.
      subst i.
      replace (n_pre + 1 - 1) with n_pre in Hc by lia.
      exact Hc.
Qed.

Lemma proof_of_p063_fibfib_return_wit_2 : p063_fibfib_return_wit_2.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - entailer!.
  - Intros_p Hn2.
    Intros_p Hn1.
    Intros_p Hn0neq.
    Intros_p Hn0.
    Intros_p Hn100.
    Intros_p Hpre.
    Intros_p Hrange.
    entailer!.
    subst n_pre.
    apply problem_63_spec_base_2.
Qed.

Lemma proof_of_p063_fibfib_return_wit_3 : p063_fibfib_return_wit_3.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - entailer!.
  - Intros_p Hn1.
    Intros_p Hn0neq.
    Intros_p Hn0.
    Intros_p Hn100.
    Intros_p Hpre.
    Intros_p Hrange.
    entailer!.
    subst n_pre.
    apply problem_63_spec_base_1.
Qed.

Lemma proof_of_p063_fibfib_return_wit_4 : p063_fibfib_return_wit_4.
Proof.
  intros n_pre.
  repeat (split_pure_spatial || split_pures).
  - entailer!.
  - Intros_p Hn0.
    Intros_p Hn0lb.
    Intros_p Hn100.
    Intros_p Hpre.
    Intros_p Hrange.
    entailer!.
    subst n_pre.
    apply problem_63_spec_base_0.
Qed.
