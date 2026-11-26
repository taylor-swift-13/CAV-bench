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
From SimpleC.EE.CAV.verify_20260707_18180610697_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260707_18180610697_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p039_prime_fib.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  pre_process.
  entailer!.
  all: pose proof (pf_state_sum_bound count f2 (f1 + f2) PreH4) as Hb.
  all: destruct Hb as [Hb1 [Hb2 Hb3]].
  all: nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  replace (1 + 2) with 3 by nia.
  exact pf_state_init.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  all: pose proof (pf_state_bounds count f2 (f1 + f2) PreH4) as Hb.
  all: nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  intros Hneq k Hk.
  destruct Hk as [Hk1 Hk2].
  destruct (Z_lt_le_dec k w) as [Hkw | Hkw].
  - apply PreH11; [assumption | split; assumption].
  - assert (k <= w) by (apply Z.lt_succ_r; assumption).
    assert (k = w) by (apply Z.le_antisymm; assumption).
    subst k. assumption.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  pre_process.
  entailer!.
  - apply store_int_undef_store_int.
  - apply pf_state_prime_step with (n := n_pre) (w := w); try assumption; try nia.
    intros k Hk.
    specialize (PreH11 PreH19 k Hk).
    assumption.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  pre_process.
  entailer!.
  - apply store_int_undef_store_int.
  - apply pf_state_nonprime_step; try assumption.
    all: specialize (PreH10 PreH19); tauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  pre_process.
  entailer!.
  - apply store_int_undef_store_int.
  - apply pf_state_nonprime_step; try assumption.
    all: intro Heq;
         assert (Z.rem f1 w <> 0)
           by (apply prime_candidate_mod_nonzero with (w := w); try nia; try (rewrite Heq; auto));
         rewrite Heq in *;
         contradiction.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  pre_process.
  entailer!.
  apply pf_state_prime_return with (count := count_2) (f2 := f2_2) (w := w); try assumption; try nia.
  intros k Hk.
  specialize (PreH11 PreH19 k Hk).
  assumption.
Qed.
