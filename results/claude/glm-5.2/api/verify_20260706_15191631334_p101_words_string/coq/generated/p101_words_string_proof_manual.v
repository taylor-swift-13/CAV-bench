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
From SimpleC.EE.CAV.verify_20260706_15191631334_p101_words_string Require Import p101_words_string_goal.
From SimpleC.EE.CAV.verify_20260706_15191631334_p101_words_string Require Import p101_words_string_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p101_words_string.
Local Open Scope sac.

Ltac derive_start :=
  match goal with
  | [ H : split_scan_state_101 ?s ?i ?start ?rows |- _ ] =>
    unfold split_scan_state_101 in H;
    destruct H as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | ]
  end.

Ltac prove_delim_nonempty :=
  match goal with
  | [ H : split_scan_state_101 ?s ?i ?start ?rows |- split_scan_state_101 ?s (?i + 1) (-1) ?rows' ] =>
    eapply split_scan_state_101_step_delim_nonempty;
    [ eassumption
    | derive_start
    | unfold is_delim_z_101; rewrite <- (c_string_Znth_before_101 s i) by lia;
      match goal with [ H2 : Znth ?i0 (c_string ?s0) 0 = ?c |- _ ] => rewrite H2 end;
      reflexivity
    | lia ]
  end.

Ltac prove_delim_empty :=
  match goal with
  | [ H : split_scan_state_101 ?s ?i ?start ?rows |- split_scan_state_101 ?s (?i + 1) ?start' ?rows' ] =>
    eapply split_scan_state_101_step_delim_empty;
    [ eassumption
    | unfold is_delim_z_101; rewrite <- (c_string_Znth_before_101 s i) by lia;
      match goal with [ H2 : Znth ?i0 (c_string ?s0) 0 = ?c |- _ ] => rewrite H2 end;
      reflexivity
    | lia ]
  end.

Ltac prove_nondelim_start :=
  match goal with
  | [ H : split_scan_state_101 ?s ?i ?start ?rows |- split_scan_state_101 ?s (?i + 1) ?start' ?rows' ] =>
    eapply split_scan_state_101_step_nondelim_start;
    [ eassumption
    | unfold is_delim_z_101; rewrite <- (c_string_Znth_before_101 s i) by lia;
      intro H32; intro H44;
      match goal with [ H2 : Znth ?i0 (c_string ?s0) 0 <> 32 |- _ ] => destruct H2 as [H32' | H44']; congruence; congruence end;
      reflexivity
    | lia ]
  end.

Ltac prove_nondelim_continue :=
  match goal with
  | [ H : split_scan_state_101 ?s ?i ?start ?rows |- split_scan_state_101 ?s (?i + 1) ?start' ?rows' ] =>
    eapply split_scan_state_101_step_nondelim_continue;
    [ eassumption
    | derive_start
    | unfold is_delim_z_101; rewrite <- (c_string_Znth_before_101 s i) by lia;
      intro H32; intro H44;
      match goal with [ H2 : Znth ?i0 (c_string ?s0) 0 <> 32 |- _ ] => destruct H2 as [H32' | H44']; congruence; congruence end;
      reflexivity
    | lia ]
  end.

Lemma proof_of_words_string_entail_wit_1 : words_string_entail_wit_1.
Proof. Admitted.

Lemma proof_of_words_string_entail_wit_2_1 : words_string_entail_wit_2_1.
Proof.
  left. pre_process. Exists nil rows_2 ptrs_2.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; apply word_payload_101_empty; lia);
       try (dump_pre_spatial; rewrite Zlength_nil; reflexivity).
Qed.

Lemma proof_of_words_string_entail_wit_2_2 : words_string_entail_wit_2_2.
Proof.
  left. pre_process. Exists nil rows_2 ptrs_2.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; apply word_payload_101_empty; lia);
       try (dump_pre_spatial; rewrite Zlength_nil; reflexivity).
Qed.

Lemma proof_of_words_string_entail_wit_2_3 : words_string_entail_wit_2_3.
Proof.
  left. pre_process. Exists nil rows_2 ptrs_2.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; apply word_payload_101_empty; lia);
       try (dump_pre_spatial; rewrite Zlength_nil; reflexivity).
Qed.

Lemma proof_of_words_string_entail_wit_2_4 : words_string_entail_wit_2_4.
Proof.
  left. pre_process. Exists nil rows_2 ptrs_2.
  unfold store_string.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; apply word_payload_101_empty; lia);
       try (dump_pre_spatial; rewrite Zlength_nil; reflexivity).
Qed.

Lemma proof_of_words_string_entail_wit_3 : words_string_entail_wit_3.
Proof.
  left. pre_process.
  Exists (word_payload_101 str_l start (start + (k + 1))).
  Exists rows_2. Exists ptrs_2.
  unfold store_string.
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; symmetry; rewrite PreH17; rewrite word_payload_101_step by lia; reflexivity);
       try (dump_pre_spatial; rewrite PreH17; rewrite word_payload_101_step by lia;
            rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH18; lia).
Qed.

Lemma proof_of_words_string_entail_wit_4 : words_string_entail_wit_4.
Proof.
  left. pre_process.
  Exists (word_row_101 str_l start i).
  Exists rows_2. Exists ptrs_2. Exists (Znth i (c_string str_l) 0).
  unfold store_string.
  entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; rewrite word_row_101_unfold; assert (k = len) by lia; rewrite H; rewrite PreH17; reflexivity);
       try (dump_pre_spatial; rewrite word_row_101_unfold; assert (k = len) by lia; rewrite H; rewrite PreH17; rewrite Zlength_word_payload_101 by lia; lia).
Qed.

Lemma proof_of_words_string_entail_wit_5_1 : words_string_entail_wit_5_1.
Proof.
  Left. pre_process.
  Exists (rows_2 ++ [word_row_101 str_l start i]).
  Exists (ptrs_2 ++ [w]).
  sep_apply_l_atomic (words_rows_heap_101_app_single ptrs_2 rows_2 w (word_row_101 str_l start i)).
  - dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH14; lia.
  - unfold store_string. entailer!.
    try (prove_delim_nonempty).
    all: try assumption; try lia; try reflexivity;
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH14; lia);
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia).
Qed.

Lemma proof_of_words_string_entail_wit_5_2 : words_string_entail_wit_5_2.
Proof.
  Right. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_delim_empty).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_3 : words_string_entail_wit_5_3.
Proof.
  Left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_delim_empty).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_4 : words_string_entail_wit_5_4.
Proof.
  Right. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_nondelim_start).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_5 : words_string_entail_wit_5_5.
Proof.
  Left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_nondelim_start).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_6 : words_string_entail_wit_5_6.
Proof.
  Right. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_nondelim_continue).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_7 : words_string_entail_wit_5_7.
Proof.
  Left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_nondelim_continue).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_8 : words_string_entail_wit_5_8.
Proof.
  Right. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_delim_empty).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_5_9 : words_string_entail_wit_5_9.
Proof.
  Left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  try (prove_delim_empty).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_6_1 : words_string_entail_wit_6_1.
Proof.
  left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_6_2 : words_string_entail_wit_6_2.
Proof.
  left. pre_process. Exists rows_2 ptrs_2.
  unfold store_string. entailer!.
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_7 : words_string_entail_wit_7.
Proof.
  left. pre_process.
  Exists (word_payload_101 str_l start (start + (k + 1))).
  Exists rows_2. Exists ptrs_2.
  unfold store_string. entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; symmetry; rewrite PreH17; rewrite word_payload_101_step by lia; reflexivity);
       try (dump_pre_spatial; rewrite PreH17; rewrite word_payload_101_step by lia;
            rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH18; lia).
Qed.

Lemma proof_of_words_string_entail_wit_8 : words_string_entail_wit_8.
Proof.
  left. pre_process.
  Exists (word_row_101 str_l start n).
  Exists (rows_2 ++ [word_row_101 str_l start n]).
  Exists (ptrs_2 ++ [w]).
  sep_apply_l_atomic (words_rows_heap_101_app_single ptrs_2 rows_2 w (word_row_101 str_l start n)).
  - dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia.
  - unfold store_string. entailer!.
    try (dump_pre_spatial; eapply split_scan_state_101_final_nonempty; [ eassumption | derive_start ]).
    all: try assumption; try lia; try reflexivity;
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia);
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH16; lia);
         try (dump_pre_spatial; rewrite word_row_101_unfold; assert (k = len) by lia; rewrite H; rewrite PreH18; reflexivity).
Qed.

Lemma proof_of_words_string_entail_wit_9_1 : words_string_entail_wit_9_1.
Proof.
  Left. pre_process.
  Exists (rows_2 ++ [word_row_101 str_l start n]).
  Exists (ptrs_2 ++ [w]).
  sep_apply_l_atomic (words_rows_heap_101_app_single ptrs_2 rows_2 w (word_row_101 str_l start n)).
  - dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia.
  - unfold store_string. entailer!.
    try (dump_pre_spatial; eapply split_scan_state_101_final_nonempty; [ eassumption | derive_start ]).
    all: try assumption; try lia; try reflexivity; try (dump_pre_spatial; exact PreH14);
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH15; lia);
         try (dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite PreH16; lia).
Qed.

Lemma proof_of_words_string_entail_wit_9_2 : words_string_entail_wit_9_2.
Proof.
  Right. pre_process. Exists rows ptrs.
  unfold store_string. entailer!.
  try (dump_pre_spatial; eapply split_scan_state_101_final_empty; eassumption).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_entail_wit_9_3 : words_string_entail_wit_9_3.
Proof.
  Left. pre_process. Exists rows ptrs.
  unfold store_string. entailer!.
  try (dump_pre_spatial; eapply split_scan_state_101_final_empty; eassumption).
  all: try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_words_string_return_wit_1 : words_string_return_wit_1.
Proof.
  left. pre_process.
  Exists ptrs. Exists rows. Exists data_2.
  unfold store_string. entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; unfold split_scan_state_101 in PreH13; destruct PreH13 as [_ [_ [[_ Hbad] | [_ _]]]]; exfalso; lia);
       try (dump_pre_spatial; pose proof (Zlength_nonneg rows); pose proof PreH12; lia);
       try (dump_pre_spatial; exact PreH14).
Qed.

Lemma proof_of_words_string_return_wit_2 : words_string_return_wit_2.
Proof.
  left. pre_process.
  Exists ptrs. Exists rows. Exists data_2.
  unfold store_string. entailer!.
  all: try assumption; try lia; try reflexivity;
       try (dump_pre_spatial; unfold split_scan_state_101 in PreH13; destruct PreH13 as [_ [_ [[_ Hbad] | [_ _]]]]; exfalso; lia);
       try (dump_pre_spatial; pose proof (Zlength_nonneg rows); pose proof PreH12; lia);
       try (dump_pre_spatial; exact PreH14).
Qed.

Lemma proof_of_words_string_partial_solve_wit_4_pure_split_goal_1 :
  words_string_partial_solve_wit_4_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_4_pure :
  words_string_partial_solve_wit_4_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_5_pure_split_goal_1 :
  words_string_partial_solve_wit_5_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_5_pure :
  words_string_partial_solve_wit_5_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_6_pure_split_goal_1 :
  words_string_partial_solve_wit_6_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_6_pure :
  words_string_partial_solve_wit_6_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_7_pure_split_goal_1 :
  words_string_partial_solve_wit_7_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_7_pure :
  words_string_partial_solve_wit_7_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_11_pure_split_goal_1 :
  words_string_partial_solve_wit_11_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_11_pure :
  words_string_partial_solve_wit_11_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_12_pure_split_goal_1 :
  words_string_partial_solve_wit_12_pure_split_goal_1.
Proof. intros. pre_process. dump_pre_spatial.
  unfold split_scan_state_101 in PreH30.
  destruct PreH30 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.

Lemma proof_of_words_string_partial_solve_wit_12_pure :
  words_string_partial_solve_wit_12_pure.
Proof. left. intros. pre_process. dump_pre_spatial. split_pures.
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | pose proof PreH3; pose proof PreH6; pose proof PreH20; lia ].
  - unfold split_scan_state_101 in PreH17.
    destruct PreH17 as [_ [_ [[_ Hbad] | [Hstart _]]]]; [ exfalso; lia | lia ]. Qed.
