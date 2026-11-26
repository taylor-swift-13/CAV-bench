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
From SimpleC.EE.CAV.verify_20260720_103529v_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p103_rounded_avg.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_safety_wit_19 : p103_rounded_avg_safety_wit_19.
Proof.
  pre_process.
  prop_apply (valid_store_int (&("orig"))).
  Intros.
  split_pures.
  - assert (Hbound : Zlength (prefix ++ suffix) <= orig).
    {
      clear -H9.
      induction H9.
      - rewrite Zlength_cons, Zlength_nil. lia.
      - rewrite Zlength_app in *.
        rewrite Zlength_cons, Zlength_nil in *.
        lia.
      - rewrite Zlength_app in *.
        rewrite Zlength_cons, Zlength_nil in *.
        lia.
    }
    dump_pre_spatial.
    rewrite Zlength_app in Hbound.
    pose proof Zlength_nonneg prefix.
    lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_23 : p103_rounded_avg_safety_wit_23.
Proof.
  pre_process.
  prop_apply (valid_store_int (&("orig"))).
  Intros.
  split_pures.
  - assert (Hbound : Zlength bs <= orig).
    {
      clear -H8.
      induction H8.
      - rewrite Zlength_cons, Zlength_nil. lia.
      - rewrite Zlength_app in *.
        rewrite Zlength_cons, Zlength_nil in *.
        lia.
      - rewrite Zlength_app in *.
        rewrite Zlength_cons, Zlength_nil in *.
        lia.
    }
    dump_pre_spatial.
    lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_27 : p103_rounded_avg_safety_wit_27.
Proof.
  pre_process.
  prop_apply (valid_store_int (&("i"))).
  Intros.
  split_pures.
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_35 : p103_rounded_avg_safety_wit_35.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (0 <= num mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    lia.
  - dump_pre_spatial.
    assert (0 <= num mod 2 < 2) by (apply Z.mod_pos_bound; lia).
    lia.
Qed.
