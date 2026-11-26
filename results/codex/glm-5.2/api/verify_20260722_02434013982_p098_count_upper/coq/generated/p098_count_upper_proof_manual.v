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
From SimpleC.EE.CAV.verify_20260722_02434013982_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
From SimpleC.EE.CAV.verify_20260722_02434013982_p098_count_upper Require Import p098_count_upper_lib.
Local Open Scope sac.

(* === Safety VCs: overflow check for count + 1 (pure-only RHS) === *)

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_nonneg i l) as Hnn.
  match goal with H : 0 <= i |- _ => pose proof (count_upper_even_upto_le i l H) as Hle end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_13 : p098_count_upper_safety_wit_13.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_nonneg i l) as Hnn.
  match goal with H : 0 <= i |- _ => pose proof (count_upper_even_upto_le i l H) as Hle end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_15 : p098_count_upper_safety_wit_15.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_nonneg i l) as Hnn.
  match goal with H : 0 <= i |- _ => pose proof (count_upper_even_upto_le i l H) as Hle end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_17 : p098_count_upper_safety_wit_17.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_nonneg i l) as Hnn.
  match goal with H : 0 <= i |- _ => pose proof (count_upper_even_upto_le i l H) as Hle end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_19 : p098_count_upper_safety_wit_19.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_nonneg i l) as Hnn.
  match goal with H : 0 <= i |- _ => pose proof (count_upper_even_upto_le i l H) as Hle end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

(* === Entailment VC: loop initialization === *)

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  match goal with H : retval = len |- _ => subst retval end.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold count_upper_even_upto. simpl. lia.
    + dump_pre_spatial. assumption.
Qed.

(* === Entailment VCs: loop step (7 branches) === *)

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  match goal with Hznth : Znth i l 0 = 85 |- _ => rewrite Hznth in Hstep end.
  rewrite is_upper_vowel_85 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  match goal with Hznth : Znth i l 0 = 73 |- _ => rewrite Hznth in Hstep end.
  rewrite is_upper_vowel_73 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  match goal with Hznth : Znth i l 0 = 65 |- _ => rewrite Hznth in Hstep end.
  rewrite is_upper_vowel_65 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  match goal with Hznth : Znth i l 0 = 69 |- _ => rewrite Hznth in Hstep end.
  rewrite is_upper_vowel_69 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  match goal with Hznth : Znth i l 0 = 79 |- _ => rewrite Hznth in Hstep end.
  rewrite is_upper_vowel_79 in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hilt : i < Zlength l) by lia.
  match goal with Hi : 0 <= i |- _ => pose proof (Znth_app1 l (cons 0 nil) i Hi Hilt) as Hz end.
  rewrite Hz in *.
  assert (Hmod : (i % 2)%Z = 0) by assumption.
  pose proof (is_even_index_rem_true i Hmod) as Hei.
  rewrite Hei in Hstep.
  assert (Hne65 : Znth i l 0 <> 65) by assumption.
  assert (Hne69 : Znth i l 0 <> 69) by assumption.
  assert (Hne73 : Znth i l 0 <> 73) by assumption.
  assert (Hne79 : Znth i l 0 <> 79) by assumption.
  assert (Hne85 : Znth i l 0 <> 85) by assumption.
  pose proof (is_upper_vowel_false (Znth i l 0) Hne65 Hne69 Hne73 Hne79 Hne85) as Huv.
  rewrite Huv in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  match goal with Hi : 0 <= i |- _ => pose proof (count_upper_even_upto_step i l Hi) as Hstep end.
  assert (Hmod : (i % 2)%Z <> 0) by assumption.
  pose proof (is_even_index_rem_false i Hmod) as Hei.
  rewrite Hei in Hstep.
  simpl in Hstep.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. assumption.
Qed.

(* === Return VC === *)

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  pose proof (count_upper_even_upto_from_eq l) as Heq.
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold problem_98_spec.
      rewrite <- Heq.
      match goal with Hlen : Zlength l = len |- _ => rewrite Hlen end.
      assumption.
Qed.
