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
From SimpleC.EE.CAV.verify_20260706_220807v_p039_prime_fib Require Import p039_prime_fib_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_220807v_p039_prime_fib.p039_prime_fib_lib.
Local Open Scope sac.

Ltac solve_small_k :=
  let kk :=
    lazymatch goal with
    | k : Z |- _ => constr:(k)
    | k_2 : Z |- _ => constr:(k_2)
    end in
  destruct (Z.eq_dec kk 2) as [->|Hk2]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 3) as [->|Hk3]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 4) as [->|Hk4]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 5) as [->|Hk5]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 6) as [->|Hk6]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 7) as [->|Hk7]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 8) as [->|Hk8]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 9) as [->|Hk9]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 10) as [->|Hk10]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 11) as [->|Hk11]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 12) as [->|Hk12]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 13) as [->|Hk13]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 14) as [->|Hk14]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 15) as [->|Hk15]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 16) as [->|Hk16]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 17) as [->|Hk17]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 18) as [->|Hk18]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 19) as [->|Hk19]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 20) as [->|Hk20]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 21) as [->|Hk21]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 22) as [->|Hk22]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 23) as [->|Hk23]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 24) as [->|Hk24]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 25) as [->|Hk25]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 26) as [->|Hk26]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 27) as [->|Hk27]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 28) as [->|Hk28]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 29) as [->|Hk29]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 30) as [->|Hk30]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 31) as [->|Hk31]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 32) as [->|Hk32]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 33) as [->|Hk33]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 34) as [->|Hk34]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 35) as [->|Hk35]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 36) as [->|Hk36]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 37) as [->|Hk37]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 38) as [->|Hk38]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 39) as [->|Hk39]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 40) as [->|Hk40]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 41) as [->|Hk41]; [vm_compute in *; lia|];
  destruct (Z.eq_dec kk 42) as [->|Hk42]; [vm_compute in *; lia|];
  lia.

Lemma proof_of_p039_prime_fib_safety_wit_5 : p039_prime_fib_safety_wit_5.
Proof.
  right; pre_process; split_pures; dump_pre_spatial; solve_small_k.
Qed.

Lemma proof_of_p039_prime_fib_safety_wit_8 : p039_prime_fib_safety_wit_8.
Proof.
  right; pre_process; split_pures; dump_pre_spatial; solve_small_k.
Qed.

Lemma proof_of_p039_prime_fib_safety_wit_12 : p039_prime_fib_safety_wit_12.
Proof.
  right; pre_process; split_pures; dump_pre_spatial; solve_small_k.
Qed.

Lemma proof_of_p039_prime_fib_entail_wit_1 : p039_prime_fib_entail_wit_1.
Proof.
  right.
  pre_process.
  Exists 2.
  split_pures.
  all: dump_pre_spatial; vm_compute; lia.
Qed.

Lemma proof_of_p039_prime_fib_entail_wit_2 : p039_prime_fib_entail_wit_2.
Proof.
  right.
  pre_process.
  Exists k_2.
  split_pures.
  1-8: dump_pre_spatial; try assumption; try lia.
  - dump_pre_spatial.
    subst f1 f2.
    vm_compute in *.
    solve_small_k.
  - dump_pre_spatial.
    apply NoDivisorBelow_2.
Qed.

Lemma proof_of_p039_prime_fib_entail_wit_3 : p039_prime_fib_entail_wit_3.
Proof.
  right.
  pre_process.
  Exists k_2.
  split_pures.
  1-9: dump_pre_spatial; try assumption; try lia.
  - dump_pre_spatial.
    apply NoDivisorBelow_succ; assumption.
Qed.
