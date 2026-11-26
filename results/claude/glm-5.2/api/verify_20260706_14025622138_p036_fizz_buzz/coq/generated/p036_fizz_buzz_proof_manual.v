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
From SimpleC.EE.CAV.verify_20260706_14025622138_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260706_14025622138_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import coins_36.
Local Open Scope sac.

(* === Safety wit 10 === *)
Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. pose proof (count_digit7_nonneg q). pose proof (count_digit7_nonneg i_2). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. pose proof (count_digit7_nonneg q). pose proof (count_digit7_nonneg i_2). split_pures. dump_pre_spatial. nia. dump_pre_spatial. rewrite Hr in *. nia. Qed.

(* === Safety wit 23 === *)
Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. pose proof (count_digit7_nonneg q). pose proof (count_digit7_nonneg i_2). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. pose proof (count_digit7_nonneg q). pose proof (count_digit7_nonneg i_2). split_pures. dump_pre_spatial. nia. dump_pre_spatial. rewrite Hr in *. nia. Qed.

(* === Entailment wit 1 === *)
Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof. right. pre_process. Qed.

(* === Entailment wit 2 === *)
Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof. pre_process. assert (Hige0 : 0 <= i) by lia. pose proof (count_digit7_le_q i Hige0). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof. right. pre_process. assert (Hige0 : 0 <= i) by lia. pose proof (count_digit7_le_q i Hige0). split_pure_spatial. cancel. dump_pre_spatial. rewrite Hr in *. nia. Qed.

(* === Entailment wit 3_1 (11-branch step, q%10==7) === *)
Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). pose proof (count_digit7_nonneg (q ÷ 10)). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof. pre_process. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). pose proof (count_digit7_nonneg (q ÷ 10)). split_pure_spatial. cancel. split_pures. dump_pre_spatial. nia. dump_pre_spatial. nia. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

(* === Entailment wit 3_2 (11-branch step, q%10!=7) === *)
Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } pose proof (count_digit7_nonneg (q ÷ 10)). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof. pre_process. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } pose proof (count_digit7_nonneg (q ÷ 10)). split_pure_spatial. cancel. split_pures. dump_pre_spatial. nia. dump_pre_spatial. nia. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

(* === Entailment wit 4 === *)
Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof. pre_process. assert (Hige0 : 0 <= i) by lia. pose proof (count_digit7_le_q i Hige0). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof. right. pre_process. assert (Hige0 : 0 <= i) by lia. pose proof (count_digit7_le_q i Hige0). split_pure_spatial. cancel. dump_pre_spatial. rewrite Hr in *. nia. Qed.

(* === Entailment wit 5_1 (13-branch step, q%10==7) === *)
Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). pose proof (count_digit7_nonneg (q ÷ 10)). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof. pre_process. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 1 + count_digit7 (q ÷ 10)) by (rewrite Hrec, PreH1; reflexivity). pose proof (count_digit7_nonneg (q ÷ 10)). split_pure_spatial. cancel. split_pures. dump_pre_spatial. nia. dump_pre_spatial. nia. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

(* === Entailment wit 5_2 (13-branch step, q%10!=7) === *)
Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } pose proof (count_digit7_nonneg (q ÷ 10)). dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof. pre_process. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof. right. pre_process. assert (Hqge0 : 0 <= q) by lia. assert (Hqbd : q <= 99999) by lia. pose proof (count_digit7_rec_rem q Hqge0 Hqbd) as Hrec. assert (Hr : count_digit7 q = 0 + count_digit7 (q ÷ 10)). { rewrite Hrec. destruct (Z.eqb (Z.rem q 10) 7) eqn:He. rewrite He in PreH1; exfalso; lia. reflexivity. } pose proof (count_digit7_nonneg (q ÷ 10)). split_pure_spatial. cancel. split_pures. dump_pre_spatial. nia. dump_pre_spatial. nia. dump_pre_spatial. assert (0 <= q ÷ 10) by (apply Z.quot_pos; lia). lia. Qed.

(* === Entailment wit 6_1 (11-branch exit) === *)
Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof. right. pre_process. assert (Hq0 : q = 0) by lia. rewrite Hq0 in *. rewrite count_digit7_0 in *. assert (Hige0 : 0 <= i) by lia. assert (Hi11 : Z.rem i 11 = 0) by lia. pose proof (fizzbuzz_term_11 i Hi11) as Hft. pose proof (fizzbuzz_upto_succ i Hige0) as Hsu. split_pure_spatial. cancel. split_pures. all: dump_pre_spatial. lia. lia. rewrite Hsu, Hft; lia. lia. lia. lia. lia. Qed.

(* === Entailment wit 6_2 (13-branch exit) === *)
Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof. right. pre_process. assert (Hq0 : q = 0) by lia. rewrite Hq0 in *. rewrite count_digit7_0 in *. assert (Hige0 : 0 <= i) by lia. assert (Hi13 : Z.rem i 13 = 0) by lia. assert (Hi11ne : Z.rem i 11 <> 0) by lia. pose proof (fizzbuzz_term_13_not11 i Hi11ne Hi13) as Hft. pose proof (fizzbuzz_upto_succ i Hige0) as Hsu. split_pure_spatial. cancel. split_pures. all: dump_pre_spatial. lia. lia. rewrite Hsu, Hft; lia. lia. lia. lia. lia. Qed.

(* === Entailment wit 6_3 (outer loop step, neither 11 nor 13) === *)
Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof. pre_process. dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof. pre_process. assert (Hige0 : 0 <= i) by lia. assert (Hi11ne : Z.rem i 11 <> 0) by lia. assert (Hi13ne : Z.rem i 13 <> 0) by lia. pose proof (fizzbuzz_term_neither i Hi11ne Hi13ne) as Hft. pose proof (fizzbuzz_upto_succ i Hige0) as Hsu. dump_pre_spatial. rewrite Hr in *. nia. Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof. right. pre_process. assert (Hige0 : 0 <= i) by lia. assert (Hi11ne : Z.rem i 11 <> 0) by lia. assert (Hi13ne : Z.rem i 13 <> 0) by lia. pose proof (fizzbuzz_term_neither i Hi11ne Hi13ne) as Hft. pose proof (fizzbuzz_upto_succ i Hige0) as Hsu. split_pure_spatial. cancel. split_pures. dump_pre_spatial. nia. dump_pre_spatial. rewrite Hr in *. nia. Qed.

(* === Return wit 1 === *)
Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof. pre_process. assert (Hi : i = n_pre) by lia. rewrite Hi in *. unfold problem_36_spec_z. dump_pre_spatial. lia. Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof. right. pre_process. assert (Hi : i = n_pre) by lia. rewrite Hi in *. unfold problem_36_spec_z. split_pure_spatial. cancel. dump_pre_spatial. lia. Qed.
