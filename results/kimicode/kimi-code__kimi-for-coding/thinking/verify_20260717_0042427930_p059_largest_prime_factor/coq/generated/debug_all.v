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
From SimpleC.EE.CAV.verify_20260717_0042427930_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

Lemma t_safety_wit_3 : largest_prime_factor_safety_wit_3. Proof. pre_process. Show. Abort.
Lemma t_safety_wit_5 : largest_prime_factor_safety_wit_5. Proof. pre_process. Show. Abort.
Lemma t_safety_wit_6 : largest_prime_factor_safety_wit_6. Proof. pre_process. Show. Abort.
Lemma t_safety_wit_7 : largest_prime_factor_safety_wit_7. Proof. pre_process. Show. Abort.
Lemma t_entail_wit_1 : largest_prime_factor_entail_wit_1. Proof. pre_process. Show. Abort.
Lemma t_entail_wit_2 : largest_prime_factor_entail_wit_2. Proof. pre_process. Show. Abort.
Lemma t_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1. Proof. pre_process. Show. Abort.
Lemma t_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2. Proof. pre_process. Show. Abort.
Lemma t_entail_wit_4 : largest_prime_factor_entail_wit_4. Proof. pre_process. Show. Abort.
Lemma t_return_wit_1 : largest_prime_factor_return_wit_1. Proof. pre_process. Show. Abort.
