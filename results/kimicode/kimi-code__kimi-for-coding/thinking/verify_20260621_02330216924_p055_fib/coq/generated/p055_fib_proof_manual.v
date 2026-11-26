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
From SimpleC.EE.CAV.verify_20260621_02330216924_p055_fib Require Import p055_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p055_fib.
Local Open Scope sac.

Lemma proof_of_p055_fib_safety_wit_4 : p055_fib_safety_wit_4.
Proof.
  pre_process.
  all: split_pures;
       dump_pre_spatial;
       unfold fib_step_int_range in H2;
       assert (Hrng : 2 <= i <= n_pre) by lia;
       specialize (H2 i Hrng);
       rewrite H5, H6 in *;
       lia.
Qed.

Lemma proof_of_p055_fib_safety_wit_5 : p055_fib_safety_wit_5.
Proof.
  pre_process.
  all: split_pures;
       dump_pre_spatial;
       unfold fib_step_int_range in H2;
       assert (Hrng : 2 <= i <= n_pre) by lia;
       specialize (H2 i Hrng);
       replace ((a + b) - a) with b by lia;
       rewrite H6 in *;
       assert (Hnn1 : 0 <= fib_seq (i - 2)) by (unfold fib_seq; apply Zle_0_nat);
       assert (Hnn2 : 0 <= fib_seq (i - 1)) by (unfold fib_seq; apply Zle_0_nat);
       lia.
Qed.

Lemma proof_of_p055_fib_entail_wit_1 : p055_fib_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p055_fib_entail_wit_2 : p055_fib_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    all: try (rewrite fib_seq_step by lia; replace (i + 1 - 1) with i by lia; auto).
    all: try (replace ((a + b) - a) with b by lia; replace (i + 1 - 2) with (i - 1) by lia; auto).
    all: try lia.
Qed.

Lemma proof_of_p055_fib_return_wit_1 : p055_fib_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - entailer!.
    unfold problem_55_spec.
    split.
    + lia.
    + rewrite H6.
      replace (i - 1) with n_pre by lia.
      reflexivity.
Qed.
