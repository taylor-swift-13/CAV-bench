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
From SimpleC.EE.CAV.verify_20260711_18515431836_p049_modp Require Import p049_modp_goal.
From SimpleC.EE.CAV.verify_20260711_18515431836_p049_modp Require Import p049_modp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p049_modp.
Local Open Scope sac.

Lemma proof_of_modp_safety_wit_5_split_goal_1 : modp_safety_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_modp_safety_wit_5_split_goal_2 : modp_safety_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_modp_safety_wit_5 : modp_safety_wit_5.
Proof.
  pre_process.
  (* % is Z.rem ; out = Z.rem (2^i) p_pre with p_pre >= 2, hence 0 <= out < p_pre *)
  pose proof (Z.pow_nonneg 2 i ltac:(lia)) as Hpow.
  pose proof (Z.rem_bound_pos (2 ^ i) p_pre ltac:(lia) ltac:(lia)) as Hb.
  rewrite <- PreH4 in Hb.
  (* now 0 <= out < p_pre and p_pre * 2 <= INT_MAX bound out*2 *)
  entailer!.
Qed.

Lemma proof_of_modp_entail_wit_1_split_goal_1 : modp_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_modp_entail_wit_1 : modp_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  (* remaining: 1 = 2^0 % p_pre ; 2^0 = 1, and Z.rem 1 p_pre = 1 since p_pre > 1 *)
  rewrite Z.pow_0_r.
  rewrite Z.rem_1_l by lia.
  reflexivity.
Qed.

Lemma proof_of_modp_entail_wit_2_split_goal_1 : modp_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_modp_entail_wit_2 : modp_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  (* remaining: (out*2) % p_pre = 2^(i+1) % p_pre, out = 2^i % p_pre  (% = Z.rem) *)
  rewrite PreH4.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  reflexivity.
Qed.

Lemma proof_of_modp_return_wit_1_split_goal_1 : modp_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_modp_return_wit_1 : modp_return_wit_1.
Proof.
  pre_process.
  entailer!.
  (* problem_49_spec n p out : (n>=0/\p>0) -> out = 2^n mod p (Z.modulo) ; here i = n_pre,
     out = Z.rem (2^i) p_pre, bridge Z.rem to Z.modulo since 2^n>=0 and p_pre>0 *)
  unfold problem_49_spec.
  intros _.
  assert (i = n_pre) by lia.
  subst i.
  rewrite PreH4.
  rewrite Z.rem_mod_nonneg by (try apply Z.pow_nonneg; lia).
  reflexivity.
Qed. 

