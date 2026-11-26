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
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
From SimpleC.EE.CAV.verify_20260722_09291127141_p059_largest_prime_factor Require Import p059_largest_prime_factor_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

(* Test entail_wit_3_2 *)
Lemma test_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  pre_process. entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH5 as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; try assumption; try lia.
  Show.
Abort.

(* Test entail_wit_4 *)
Lemma test_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  pre_process. entailer!.
  unfold lpf_while_inv in *.
  destruct PreH5 as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  pose proof (Z.rem_mod_nonneg n i ltac:(lia) ltac:(lia)) as Hm.
  rewrite Hm in PreH2.
  pose proof (Z.quot_div_nonneg n i ltac:(lia) ltac:(lia)) as Hd.
  rewrite Hd in *.
  assert (Hinz : i <> 0) by lia.
  pose proof (proj2 (Z.div_exact n i Hinz)) as Hdivex.
  apply Hdivex in PreH2.
  assert (Hmdivn : Z.divide (Z.div n i) n) by (exists i; lia).
  assert (Hmge2 : 2 <= Z.div n i) by nia.
  assert (Hmle : Z.div n i <= n) by (apply Z.divide_pos_le; [lia | exact Hmdivn]).
  repeat split; try assumption; try lia.
  Show.
Abort.

(* Test return_wit_1 *)
Lemma test_return_1 : largest_prime_factor_return_wit_1.
Proof.
  pre_process. entailer!.
  assert (Hconv : n ÷ i = Z.div n i) by (apply Z.quot_div_nonneg; lia).
  rewrite Hconv in PreH1.
  unfold problem_59_spec, lpf_inv in *.
  destruct PreH5 as [Ha [Hb [Hc [Hd He]]]].
  repeat split.
  Show.
Abort.
