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
From SimpleC.EE.CAV.verify_20260711_0348286749_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_goal.
From SimpleC.EE.CAV.verify_20260711_0348286749_p013_greatest_common_divisor Require Import p013_greatest_common_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p013_greatest_common_divisor.
Local Open Scope sac.

(* Z.gcd is positive whenever one argument is positive. *)
Lemma Zgcd_pos_l : forall a b : Z, a > 0 -> Z.gcd a b > 0.
Proof.
  intros a b Ha.
  assert (Z.gcd a b <> 0) by (intro Hz; apply Z.gcd_eq_0_l in Hz; lia).
  pose proof (Z.gcd_nonneg a b). lia.
Qed.

(* Core mathematical fact: Z.gcd a b satisfies the problem_13 gcd
   specification.  (i) it divides a, (ii) it divides b, (iii) it is
   an upper bound of every positive common divisor. *)
Lemma problem_13_spec_gcd : forall a b : Z,
  a > 0 -> b > 0 -> problem_13_spec a b (Z.gcd a b).
Proof.
  intros a b Ha Hb.
  unfold problem_13_spec.
  pose proof (Zgcd_pos_l a b Ha) as Hgpos.
  split; [| split].
  - apply Z.mod_divide; [lia | apply Z.gcd_divide_l].
  - apply Z.mod_divide; [lia | apply Z.gcd_divide_r].
  - intros x Hxa Hxb Hx.
    apply Z.mod_divide in Hxa; [| lia].
    apply Z.mod_divide in Hxb; [| lia].
    pose proof (Z.gcd_greatest a b x Hxa Hxb) as Hd.
    apply Z.divide_pos_le in Hd; lia.
Qed.

(* Loop back-edge, branch a < b (values swapped): the new state is
   (b % a, a) and Z.gcd (b % a) a = Z.gcd a b is preserved. *)
Lemma proof_of_greatest_common_divisor_entail_wit_2_1 : greatest_common_divisor_entail_wit_2_1.
Proof.
  unfold greatest_common_divisor_entail_wit_2_1.
  right.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem b a ltac:(lia)). exact PreH3.
  - pose proof (Z.rem_bound_pos_pos b a ltac:(lia) ltac:(lia)). lia.
Qed.

(* Loop back-edge, branch a >= b (no swap): the new state is
   (a % b, b) and Z.gcd (a % b) b = Z.gcd a b is preserved. *)
Lemma proof_of_greatest_common_divisor_entail_wit_2_2 : greatest_common_divisor_entail_wit_2_2.
Proof.
  unfold greatest_common_divisor_entail_wit_2_2.
  right.
  pre_process.
  entailer!.
  - rewrite (Z.gcd_rem a b ltac:(lia)). rewrite (Z.gcd_comm b a). exact PreH3.
  - pose proof (Z.rem_bound_pos_pos a b ltac:(lia) ltac:(lia)). lia.
Qed.

(* Return in branch a < b: b % a = 0 means a | b, so the returned value
   (the current program variable holding a) equals Z.gcd a_pre b_pre. *)
Lemma proof_of_greatest_common_divisor_return_wit_1 : greatest_common_divisor_return_wit_1.
Proof.
  unfold greatest_common_divisor_return_wit_1.
  left.
  pre_process.
  entailer!.
  assert (Ha_eq : a = Z.gcd a_pre b_pre).
  { pose proof (Z.gcd_rem b a ltac:(lia)) as Hr.
    rewrite PreH1 in Hr.
    rewrite Z.gcd_0_l in Hr.
    rewrite Z.abs_eq in Hr by lia.
    rewrite <- PreH3. exact Hr. }
  rewrite Ha_eq.
  apply problem_13_spec_gcd; lia.
Qed.

(* Return in branch a >= b: a % b = 0 means b | a, so the returned value
   (the current program variable holding b) equals Z.gcd a_pre b_pre. *)
Lemma proof_of_greatest_common_divisor_return_wit_2 : greatest_common_divisor_return_wit_2.
Proof.
  unfold greatest_common_divisor_return_wit_2.
  left.
  pre_process.
  entailer!.
  assert (Hb_eq : b = Z.gcd a_pre b_pre).
  { pose proof (Z.gcd_rem a b ltac:(lia)) as Hr.
    rewrite PreH1 in Hr.
    rewrite Z.gcd_0_l in Hr.
    rewrite Z.abs_eq in Hr by lia.
    rewrite (Z.gcd_comm b a) in Hr.
    rewrite <- PreH3. exact Hr. }
  rewrite Hb_eq.
  apply problem_13_spec_gcd; lia.
Qed.
