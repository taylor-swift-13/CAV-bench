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
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
Require Import p160_do_algebra.
From SimpleC.EE.CAV.verify_20260712_15415519972_p160_do_algebra Require Import p160_do_algebra_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Lemma proof_of_operator_code_return_wit_1 : operator_code_return_wit_1.
Proof.
  right; pre_process.
  destruct PreH5 as [_ [_ Hor]].
  destruct Hor as [H|[H|[H|[H|H]]]].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; split_pure_spatial; [cancel|entailer!].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
Qed.

Lemma proof_of_operator_code_return_wit_2 : operator_code_return_wit_2.
Proof.
  right; pre_process.
  destruct PreH5 as [_ [_ Hor]].
  destruct Hor as [H|[H|[H|[H|H]]]].
  - subst payload; simpl in *; split_pure_spatial; [cancel|entailer!].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
Qed.

Lemma proof_of_operator_code_return_wit_3 : operator_code_return_wit_3.
Proof.
  right; pre_process.
  destruct PreH4 as [_ [_ Hor]].
  destruct Hor as [H|[H|[H|[H|H]]]].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; discriminate.
  - subst payload; simpl in *; split_pure_spatial; [cancel|entailer!].
  - subst payload; simpl in *; discriminate.
Qed.

Lemma proof_of_operator_code_return_wit_4 : operator_code_return_wit_4.
Proof.
  right; pre_process.
  destruct PreH4 as [_ [_ Hor]].
  destruct Hor as [H|[H|[H|[H|H]]]].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; split_pure_spatial; [cancel|entailer!].
  - subst payload; simpl in *; discriminate.
  - subst payload; simpl in *; discriminate.
Qed.

Lemma proof_of_operator_code_return_wit_5 : operator_code_return_wit_5.
Proof.
  right; pre_process.
  destruct PreH4 as [_ [_ Hor]].
  destruct Hor as [H|[H|[H|[H|H]]]].
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; exfalso; auto.
  - subst payload; simpl in *; split_pure_spatial; [cancel|entailer!].
Qed.

Lemma proof_of_int_pow_safety_wit_3 : int_pow_safety_wit_3.
Proof.
  right; pre_process.
  unfold pow_prefix_safe_160 in PreH5.
  destruct PreH5 as [_ Hsafe].
  specialize (Hsafe (i + 1)).
  assert (0 <= i + 1 <= exp) by lia.
  specialize (Hsafe H).
  rewrite PreH4.
  unfold Zpow_160 in Hsafe.
  entailer!.
Qed.

Lemma proof_of_int_pow_entail_wit_1 : int_pow_entail_wit_1.
Proof.
  right; pre_process.
  unfold Zpow_160.
  rewrite Z.pow_0_r by lia.
  entailer!.
Qed.

Lemma proof_of_int_pow_entail_wit_2 : int_pow_entail_wit_2.
Proof.
  right; pre_process.
  rewrite PreH4.
  unfold Zpow_160.
  rewrite Z.pow_add_r by lia.
  replace (i + 1) with (i + 1)%Z by lia.
  nia.
Qed.

Lemma proof_of_int_pow_return_wit_1 : int_pow_return_wit_1.
Proof.
  right; pre_process.
  assert (i = exp) by lia.
  assert (base = base_pre) by lia.
  assert (exp = exp_pre) by lia.
  subst.
  entailer!.
Qed.
