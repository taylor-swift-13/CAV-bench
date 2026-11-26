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
From SimpleC.EE.CAV.verify_20260612_21113620552_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Engineering.string.string_lib.
Require Import p017_parse_music.
Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof.
  pre_process.
  subst retval_3.
  Exists 0 retval_2.
  replace (music_prefix_state 0 l) with 0.
  2:{ unfold music_prefix_state. rewrite Zsublist_nil by lia. vm_compute. reflexivity. }
  replace (music_prefix_output 0 l) with (@nil Z).
  2:{ unfold music_prefix_output. rewrite Zsublist_nil by lia. vm_compute. reflexivity. }
  unfold store_string, string_length, c_string.
  rewrite H7.
  simpl.
  split_pure_spatial.
  - cancel (CharArray.full music_string_pre (len + 1) (l ++ 0 :: nil)).
    cancel (((&( "n" )) # Int |-> len)).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (len + 1)).
    rewrite (IntArray.seg_empty retval_2 0 0).
    cancel.
  - unfold valid_string, all_ascii, no_inner_nul.
    entailer!.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2 : p017_parse_music_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_3 : p017_parse_music_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_4 : p017_parse_music_entail_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_5 : p017_parse_music_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_6 : p017_parse_music_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_1 : p017_parse_music_entail_wit_7_1.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_2 : p017_parse_music_entail_wit_7_2.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_3 : p017_parse_music_entail_wit_7_3.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_4 : p017_parse_music_entail_wit_7_4.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_5 : p017_parse_music_entail_wit_7_5.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_6 : p017_parse_music_entail_wit_7_6.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_7 : p017_parse_music_entail_wit_7_7.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_8 : p017_parse_music_entail_wit_7_8.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_9 : p017_parse_music_entail_wit_7_9.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_10 : p017_parse_music_entail_wit_7_10.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_11 : p017_parse_music_entail_wit_7_11.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_7_12 : p017_parse_music_entail_wit_7_12.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_8 : p017_parse_music_entail_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_9 : p017_parse_music_entail_wit_9.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_10 : p017_parse_music_entail_wit_10.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_11 : p017_parse_music_entail_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_12_1 : p017_parse_music_entail_wit_12_1.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_12_2 : p017_parse_music_entail_wit_12_2.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_12_3 : p017_parse_music_entail_wit_12_3.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_entail_wit_12_4 : p017_parse_music_entail_wit_12_4.
Proof. pre_process. Qed.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof. pre_process. Qed.
