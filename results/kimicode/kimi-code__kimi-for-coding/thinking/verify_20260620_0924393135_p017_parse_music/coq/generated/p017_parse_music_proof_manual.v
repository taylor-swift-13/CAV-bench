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
From SimpleC.EE.CAV.verify_20260620_0924393135_p017_parse_music Require Import p017_parse_music_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p017_parse_music.
Require Import p017_parse_music_lib.
Local Open Scope sac.

Lemma proof_of_p017_parse_music_entail_wit_1 : p017_parse_music_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_1 : p017_parse_music_entail_wit_2_1.
Proof.
  pre_process_default.
  Exists nil 0.
  entailer!.
  all: try rewrite music_prefix_output_step by lia;
       try rewrite music_prefix_state_step by lia;
       try rewrite Znth_app_l_no_zero by lia;
       try reflexivity; try lia.
Qed.

Lemma proof_of_p017_parse_music_entail_wit_2_2 : p017_parse_music_entail_wit_2_2.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_3 : p017_parse_music_entail_wit_2_3.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_4 : p017_parse_music_entail_wit_2_4.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_5 : p017_parse_music_entail_wit_2_5.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_6 : p017_parse_music_entail_wit_2_6.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_7 : p017_parse_music_entail_wit_2_7.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_8 : p017_parse_music_entail_wit_2_8.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_9 : p017_parse_music_entail_wit_2_9.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_10 : p017_parse_music_entail_wit_2_10.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_11 : p017_parse_music_entail_wit_2_11.
Proof. Admitted.

Lemma proof_of_p017_parse_music_entail_wit_2_12 : p017_parse_music_entail_wit_2_12.
Proof. Admitted.

Lemma proof_of_p017_parse_music_return_wit_1 : p017_parse_music_return_wit_1.
Proof. Admitted.

Lemma proof_of_p017_parse_music_return_wit_2 : p017_parse_music_return_wit_2.
Proof. Admitted.

Lemma proof_of_p017_parse_music_return_wit_3 : p017_parse_music_return_wit_3.
Proof. Admitted.

Lemma proof_of_p017_parse_music_return_wit_4 : p017_parse_music_return_wit_4.
Proof. Admitted.
