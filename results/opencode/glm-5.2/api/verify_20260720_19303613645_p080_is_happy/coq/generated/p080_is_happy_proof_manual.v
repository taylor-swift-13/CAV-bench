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
From SimpleC.EE.CAV.verify_20260720_19303613645_p080_is_happy Require Import p080_is_happy_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p080_is_happy.
Local Open Scope sac.

(* Convert all Znth i (l ++ [0]) d to Znth i l d in hypotheses *)
Ltac convert_all_znth :=
  repeat match goal with
         | H : context[Znth ?i (?ll ++ ?x :: nil) ?d] |- _ =>
           let Heq := fresh "Heq" in
           assert (Heq : Znth i (ll ++ x :: nil) d = Znth i ll d) by (apply app_Znth1; lia);
           rewrite Heq in H;
           clear Heq
         end.

Lemma proof_of_p080_is_happy_entail_wit_1 : p080_is_happy_entail_wit_1.
Proof.
  pre_process.
  match goal with H : retval = len |- _ => subst retval end.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold happy_prefix. intros k [Hk2 Hki]. lia.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (2 - 1) with 1 by lia.
      replace (2 - 2) with 0 by lia.
      convert_all_znth.
      congruence.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p080_is_happy_entail_wit_2 : p080_is_happy_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      convert_all_znth.
      unfold happy_prefix.
      intros k [Hk2 Hki].
      destruct (Z_lt_ge_dec k i) as [Hklt | Hkge].
      * match goal with H : happy_prefix i _ |- _ =>
          unfold happy_prefix in H;
          apply (H k); split; [exact Hk2 | exact Hklt]
        end.
      * assert (k = i) by lia. subst k.
        unfold happy_window_end.
        repeat split; assumption.
    + dump_pre_spatial.
      unfold happy_adjacent.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      convert_all_znth.
      congruence.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_1 : p080_is_happy_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec.
      replace (bool_of 1) with true by reflexivity.
      simpl.
      split.
      { lia. }
      { intros j Hj Hj2.
        assert (Hi : i = len) by lia. subst i.
        assert (Hhp : happy_prefix len l) by assumption.
        unfold happy_prefix, happy_window_end in Hhp.
        assert (Hkrange : 2 <= j + 2 < len) by lia.
        specialize (Hhp (j + 2) Hkrange).
        destruct Hhp as [Ha [Hb Hc]].
        replace (j + 2 - 1) with (j + 1) in Ha by lia.
        replace (j + 2 - 2) with j in Hb by lia.
        replace (j + 2 - 1) with (j + 1) in Hc by lia.
        replace (j + 2 - 2) with j in Hc by lia.
        repeat split; lia. }
Qed.

Lemma proof_of_p080_is_happy_return_wit_2 : p080_is_happy_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec.
      replace (bool_of 0) with false by reflexivity.
      simpl.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      replace ((i - 2) + 1) with (i - 1) by lia.
      replace ((i - 2) + 2) with i by lia.
      convert_all_znth.
      right; left; symmetry; assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_3 : p080_is_happy_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec.
      replace (bool_of 0) with false by reflexivity.
      simpl.
      right.
      exists (i - 2).
      split; [lia |].
      split; [lia |].
      replace ((i - 2) + 1) with (i - 1) by lia.
      replace ((i - 2) + 2) with i by lia.
      convert_all_znth.
      right; right; symmetry; assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_4 : p080_is_happy_return_wit_4.
Proof.
  pre_process.
  match goal with H : retval = len |- _ => subst retval end.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec.
      replace (bool_of 0) with false by reflexivity.
      simpl.
      right.
      exists 0.
      split; [lia |].
      split; [lia |].
      convert_all_znth.
      left; assumption.
Qed.

Lemma proof_of_p080_is_happy_return_wit_5 : p080_is_happy_return_wit_5.
Proof.
  pre_process.
  match goal with H : retval = len |- _ => subst retval end.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_80_spec.
      replace (bool_of 0) with false by reflexivity.
      simpl.
      left.
      lia.
Qed.
