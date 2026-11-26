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
From SimpleC.EE.CAV.verify_20260613_23043713808_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Require Import p132_is_nested_lib.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope sac.

Ltac solve_state_step :=
  match goal with
  | Hfull : Zlength (app ?l (cons 0 nil)) = ?len + 1,
    Hstate : ?s = subseq_state_prefix ?i ?l,
    Hst : ?s = ?v,
    Hchr : Znth ?i ?l 0 = ?c |- _ =>
      let Hlen := fresh "Hlen" in
      assert (Hlen : Zlength l = len) by (rewrite Zlength_app, Zlength_cons, Zlength_nil in Hfull; lia);
      rewrite subseq_state_prefix_S by (rewrite Hlen; lia);
      rewrite <- Hstate;
      rewrite Hst, Hchr;
      clear Hlen
  end.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n")) # Int |-> len)).
  - repeat split_pures.
    all: dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 91 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; symmetry; apply subseq_step_0_91).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 <> 91 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; rewrite (subseq_step_0_not_91 _ Hchr); reflexivity).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 91 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; symmetry; apply subseq_step_1_91).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 <> 91 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; rewrite (subseq_step_1_not_91 _ Hchr); reflexivity).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 93 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; symmetry; apply subseq_step_2_93).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 <> 93 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; rewrite (subseq_step_2_not_93 _ Hchr); reflexivity).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 = 93 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; symmetry; apply subseq_step_3_93).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  match goal with
  | Hchr : Znth i (app l (cons 0 nil)) 0 <> 93 |- _ =>
      rewrite app_Znth1 in Hchr by (rewrite Hlen; lia)
  end.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; rewrite (subseq_step_3_not_93 _ Hchr); reflexivity).
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength str_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_full.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_full. lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try (solve_state_step; rewrite (subseq_step_4 (Znth i l 0)); reflexivity).
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try match goal with
             | Hstate : ?s = subseq_state_prefix i l,
               Hn4 : ?s <> 4 |- _ =>
                 rewrite Hi in Hstate;
                 rewrite subseq_state_prefix_full in Hstate;
                 apply problem_132_spec_false;
                 rewrite <- Hstate;
                 exact Hn4
             end.
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures.
    all: dump_pre_spatial;
         try lia; try assumption; try reflexivity;
         try match goal with
             | Hstate : ?s = subseq_state_prefix i l,
               Hst4 : ?s = 4 |- _ =>
                 rewrite Hi in Hstate;
                 rewrite subseq_state_prefix_full in Hstate;
                 apply problem_132_spec_true;
                 rewrite <- Hstate;
                 exact Hst4
             end.
Qed.
