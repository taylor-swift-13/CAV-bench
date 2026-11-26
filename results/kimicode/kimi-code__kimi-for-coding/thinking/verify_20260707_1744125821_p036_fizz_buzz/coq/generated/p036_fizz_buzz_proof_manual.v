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
From SimpleC.EE.CAV.verify_20260707_1744125821_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260707_1744125821_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  pre_process;
    try (pose proof (count_digit7_nonneg q);
         entailer!).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof.
  pre_process;
    try (apply dump_spatial_left; rewrite fizzbuzz_upto_0; reflexivity).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof.
  pre_process;
    try (pose proof (count_digit7_le_self i PreH3);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial; pose proof (count_digit7_le_self i PreH3); nia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
         assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
         rewrite Hhit in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
         assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
         rewrite Hhit in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof.
  pre_process;
    try (apply dump_spatial_left; apply Z.quot_pos; lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial;
                      rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
                      assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
                      rewrite Hhit in *;
                      replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
                      lia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
         assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
         rewrite Hmiss in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
         assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
         rewrite Hmiss in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof.
  pre_process;
    try (apply dump_spatial_left; apply Z.quot_pos; lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial;
                      rewrite (Z.rem_mod_nonneg q 10 PreH8 ltac:(lia)) in PreH1;
                      assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
                      rewrite Hmiss in *;
                      replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
                      lia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof.
  pre_process;
    try (pose proof (count_digit7_le_self i PreH4);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial; pose proof (count_digit7_le_self i PreH4); nia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
         assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
         rewrite Hhit in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
         assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
         rewrite Hhit in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof.
  pre_process;
    try (apply dump_spatial_left; apply Z.quot_pos; lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial;
                      rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
                      assert (Hhit : count_digit7 q = 1 + count_digit7 (q / 10)) by (apply count_digit7_step_hit; [lia | exact PreH1]);
                      rewrite Hhit in *;
                      replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
                      lia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
         assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
         rewrite Hmiss in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
         assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
         rewrite Hmiss in *;
         replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof.
  pre_process;
    try (apply dump_spatial_left; apply Z.quot_pos; lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; apply Z.quot_pos; lia |
                      dump_pre_spatial; lia |
                      dump_pre_spatial;
                      rewrite (Z.rem_mod_nonneg q 10 PreH9 ltac:(lia)) in PreH1;
                      assert (Hmiss : count_digit7 q = count_digit7 (q / 10)) by (apply count_digit7_step_miss; [lia | exact PreH1]);
                      rewrite Hmiss in *;
                      replace (q ÷ 10) with (q / 10) in * by (symmetry; apply Z.quot_div_nonneg; lia);
                      lia].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  pre_process.
    split_pure_spatial.
    - apply store_int_undef_store_int.
    - split_pures.
      all: try solve [dump_pre_spatial; lia].
      all: try solve [
        dump_pre_spatial;
        assert (Hq0 : count_digit7 q = 0)
          by (pose proof (count_digit7_nonneg q);
              pose proof (count_digit7_le_self q PreH7);
              lia);
        rewrite Hq0 in PreH8;
        rewrite (Z.rem_mod_nonneg i 11 PreH3 ltac:(lia)) in PreH6;
        assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i)
          by (apply fizzbuzz_upto_step_div11; [exact PreH3 | exact PreH6]);
        first [lia | pose proof (fizzbuzz_upto_le_square (i + 1) ltac:(lia)); lia]
      ].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  pre_process.
    split_pure_spatial.
    - apply store_int_undef_store_int.
    - split_pures.
      all: try solve [dump_pre_spatial; lia].
      all: try solve [
        dump_pre_spatial;
        assert (Hq0 : count_digit7 q = 0)
          by (pose proof (count_digit7_nonneg q);
              pose proof (count_digit7_le_self q PreH8);
              lia);
        rewrite Hq0 in PreH9;
        rewrite (Z.rem_mod_nonneg i 13 PreH3 ltac:(lia)) in PreH6;
        assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i)
          by (apply fizzbuzz_upto_step_div13; [exact PreH3 | exact PreH6]);
        first [lia | pose proof (fizzbuzz_upto_le_square (i + 1) ltac:(lia)); lia]
      ].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg i 11 PreH4 ltac:(lia)) in PreH2;
         rewrite (Z.rem_mod_nonneg i 13 PreH4 ltac:(lia)) in PreH1;
         assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i)
           by (apply fizzbuzz_upto_step_nondiv; [exact PreH4 | exact PreH2 | exact PreH1]);
         pose proof (fizzbuzz_upto_le_square (i + 1) ltac:(lia));
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof.
  pre_process;
    try (rewrite (Z.rem_mod_nonneg i 11 PreH4 ltac:(lia)) in PreH2;
         rewrite (Z.rem_mod_nonneg i 13 PreH4 ltac:(lia)) in PreH1;
         assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i)
           by (apply fizzbuzz_upto_step_nondiv; [exact PreH4 | exact PreH2 | exact PreH1]);
         apply dump_spatial_left;
         lia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      all: try solve [dump_pre_spatial; lia].
      all: try solve [
        dump_pre_spatial;
        rewrite (Z.rem_mod_nonneg i 11 PreH4 ltac:(lia)) in PreH2;
        rewrite (Z.rem_mod_nonneg i 13 PreH4 ltac:(lia)) in PreH1;
        assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i)
          by (apply fizzbuzz_upto_step_nondiv; [exact PreH4 | exact PreH2 | exact PreH1]);
        first [lia | pose proof (fizzbuzz_upto_le_square (i + 1) ltac:(lia)); lia]
      ].
Qed.

Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof.
  pre_process;
    try (apply dump_spatial_left;
         assert (Hi : i = n_pre) by lia;
         rewrite Hi in PreH4;
         unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto in *;
         rewrite PreH4;
         rewrite Nat2Z.id;
         reflexivity).
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  pre_process.
    split_pure_spatial.
    - entailer!.
    - split_pures.
      dump_pre_spatial.
      assert (Hi : i = n_pre) by lia.
      rewrite Hi in PreH4.
      unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto in *.
      rewrite PreH4.
      rewrite Nat2Z.id.
      reflexivity.
Qed.
