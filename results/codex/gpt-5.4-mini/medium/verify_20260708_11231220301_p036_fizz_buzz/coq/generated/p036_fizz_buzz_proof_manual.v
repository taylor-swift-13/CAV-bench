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
From SimpleC.EE.CAV.verify_20260708_11231220301_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260708_11231220301_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hq : 0 < q) by lia.
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    pose proof (count_digit7_step_hit q Hq PreH1) as Hhit.
    pose proof (count_digit7_nonneg (q / 10)) as Hnn.
    assert (Hdg : 1 <= count_digit7 q).
    { rewrite Hhit. lia. }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  left.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hq : 0 < q) by lia.
    rewrite Z.rem_mod_nonneg in PreH1 by lia.
    pose proof (count_digit7_step_hit q Hq PreH1) as Hhit.
    pose proof (count_digit7_nonneg (q / 10)) as Hnn.
    assert (Hdg : 1 <= count_digit7 q).
    { rewrite Hhit. lia. }
    nia.
  - dump_pre_spatial.
    nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    all: dump_pre_spatial;
      first [ exact PreH2
            | exact PreH3
            | exact PreH4
            | exact PreH6
            | exact PreH1
            | exact PreH5
            | exact PreH7
            | exact PreH8
            | exact PreH9
            | rewrite PreH5; reflexivity
            | pose proof (count_digit7_le_self i) as Hcd; lia ].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try entailer!.
    + rewrite zdiv_equiv by lia.
      apply Z.div_pos; lia.
    + assert (Hq : 0 < q) by lia.
      rewrite Z.rem_mod_nonneg in PreH1 by lia.
      rewrite zdiv_equiv by lia.
      pose proof (count_digit7_step_hit q Hq PreH1) as Hhit.
      replace (count_2 + 1 + count_digit7 (q / 10)) with
        (count_2 + (1 + count_digit7 (q / 10))) by lia.
      rewrite <- Hhit.
      exact PreH9.
    + assert (Hq : 0 < q) by lia.
      rewrite Z.rem_mod_nonneg in PreH1 by lia.
      rewrite zdiv_equiv by lia.
      pose proof (count_digit7_step_hit q Hq PreH1) as Hhit.
      replace (count_2 + 1 + count_digit7 (q / 10)) with
        (count_2 + (1 + count_digit7 (q / 10))) by lia.
      rewrite <- Hhit.
      exact PreH10.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try entailer!.
    + rewrite zdiv_equiv by lia.
      apply Z.div_pos; lia.
    + assert (Hq : 0 < q) by lia.
      rewrite Z.rem_mod_nonneg in PreH1 by lia.
      rewrite zdiv_equiv by lia.
      pose proof (count_digit7_step_miss q Hq PreH1) as Hmiss.
      replace (count_2 + 1 + count_digit7 (q / 10)) with
        (count_2 + (1 + count_digit7 (q / 10))) by lia.
      rewrite <- Hmiss.
      exact PreH9.
    + assert (Hq : 0 < q) by lia.
      rewrite Z.rem_mod_nonneg in PreH1 by lia.
      rewrite zdiv_equiv by lia.
      pose proof (count_digit7_step_miss q Hq PreH1) as Hmiss.
      replace (count_2 + 1 + count_digit7 (q / 10)) with
        (count_2 + (1 + count_digit7 (q / 10))) by lia.
      rewrite <- Hmiss.
      exact PreH10.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  left.
  pre_process.
  split_pures.
  all: try entailer!.
  all: try (rewrite PreH6; reflexivity).
  all: try (assert (Hcd : count_digit7 i <= i) by
              (apply count_digit7_le_self; lia);
            nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  left.
  pre_process.
  split_pures.
  all: try entailer!.
  all: try (rewrite zdiv_equiv by lia; apply Z.div_pos; lia).
  all: try (
    assert (Hq : 0 < q) by lia;
    rewrite Z.rem_mod_nonneg in PreH1 by lia;
    rewrite zdiv_equiv by lia;
    pose proof (count_digit7_step_hit q Hq PreH1) as Hhit;
    replace (count_2 + 1 + count_digit7 (q / 10)) with
      (count_2 + (1 + count_digit7 (q / 10))) by lia;
    rewrite <- Hhit;
    exact PreH10).
  all: try (
    assert (Hq : 0 < q) by lia;
    rewrite Z.rem_mod_nonneg in PreH1 by lia;
    rewrite zdiv_equiv by lia;
    pose proof (count_digit7_step_hit q Hq PreH1) as Hhit;
    replace (count_2 + 1 + count_digit7 (q / 10)) with
      (count_2 + (1 + count_digit7 (q / 10))) by lia;
    rewrite <- Hhit;
    exact PreH11).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  left.
  pre_process.
  split_pures.
  all: try entailer!.
  all: try (rewrite zdiv_equiv by lia; apply Z.div_pos; lia).
  all: try (
    assert (Hq : 0 < q) by lia;
    rewrite Z.rem_mod_nonneg in PreH1 by lia;
    rewrite zdiv_equiv by lia;
    pose proof (count_digit7_step_miss q Hq PreH1) as Hmiss;
    replace (count_2 + 1 + count_digit7 (q / 10)) with
      (count_2 + (1 + count_digit7 (q / 10))) by lia;
    rewrite <- Hmiss;
    exact PreH10).
  all: try (
    assert (Hq : 0 < q) by lia;
    rewrite Z.rem_mod_nonneg in PreH1 by lia;
    rewrite zdiv_equiv by lia;
    pose proof (count_digit7_step_miss q Hq PreH1) as Hmiss;
    replace (count_2 + 1 + count_digit7 (q / 10)) with
      (count_2 + (1 + count_digit7 (q / 10))) by lia;
    rewrite <- Hmiss;
    exact PreH11).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try lia.
    all: try (
      assert (Hq0 : q = 0) by lia;
      rewrite Hq0 in PreH8;
      simpl in PreH8;
      assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i) by
        (apply fizzbuzz_upto_step_div11; lia);
      rewrite Hstep;
      exact PreH8).
    all: try (
      assert (Hsq : fizzbuzz_upto (i + 1) <= (i + 1) * (i + 1)) by
        (apply fizzbuzz_upto_le_square; lia);
      nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: try lia.
    all: try (
      assert (Hq0 : q = 0) by lia;
      rewrite Hq0 in PreH9;
      simpl in PreH9;
      assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i) by
        (apply fizzbuzz_upto_step_div13; lia);
      rewrite Hstep;
      exact PreH9).
    all: try (
      assert (Hsq : fizzbuzz_upto (i + 1) <= (i + 1) * (i + 1)) by
        (apply fizzbuzz_upto_le_square; lia);
      nia).
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  left.
  pre_process.
  split_pures.
  all: entailer!.
  lia.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  left.
  pre_process.
  split_pures.
  all: entailer!.
  lia.
Qed.
