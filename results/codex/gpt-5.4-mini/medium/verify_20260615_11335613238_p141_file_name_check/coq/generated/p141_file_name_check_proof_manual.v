Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_11335613238_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p141_file_name_check.
Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof.
  unfold p141_file_name_check_entail_wit_1_1.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof.
  unfold p141_file_name_check_entail_wit_1_2.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof.
  unfold p141_file_name_check_entail_wit_1_3.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof.
  unfold p141_file_name_check_entail_wit_1_4.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof.
  unfold p141_file_name_check_entail_wit_1_5.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof.
  unfold p141_file_name_check_entail_wit_1_6.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_2 : p141_file_name_check_entail_wit_2.
Proof.
  unfold p141_file_name_check_entail_wit_2.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_3 : p141_file_name_check_entail_wit_3.
Proof.
  unfold p141_file_name_check_entail_wit_3.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_4_1 : p141_file_name_check_entail_wit_4_1.
Proof.
  unfold p141_file_name_check_entail_wit_4_1.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_5 : p141_file_name_check_entail_wit_5.
Proof.
  unfold p141_file_name_check_entail_wit_5.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_6_1 : p141_file_name_check_entail_wit_6_1.
Proof.
  unfold p141_file_name_check_entail_wit_6_1.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_6_2 : p141_file_name_check_entail_wit_6_2.
Proof.
  unfold p141_file_name_check_entail_wit_6_2.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_7 : p141_file_name_check_entail_wit_7.
Proof.
  unfold p141_file_name_check_entail_wit_7.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.

Lemma proof_of_p141_file_name_check_entail_wit_8 : p141_file_name_check_entail_wit_8.
Proof.
  unfold p141_file_name_check_entail_wit_8.
  pre_process.
  split_pure_spatial.
  try subst retval.
  try (cancel ( &( "n" ) # Int |-> len )).
  cancel (CharArray.full file_name_pre (len + 1) (l ++ 0 :: nil)).
  split_pures.
  all: (
    dump_pre_spatial;
    try lia;
    try reflexivity;
    try (repeat rewrite app_Znth1 by lia; try lia; try (apply H14; lia));
    try (cbn [digit_count_upto dot_count_upto count_by_zb sublist]; lia)
  ).
Qed.
