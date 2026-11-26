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
From SimpleC.EE.CAV.verify_20260629_210843v_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260629_210843v_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_lib.
Local Open Scope sac.

Lemma proof_of_p014_all_prefixes_entail_wit_1_split_goal_1 : p014_all_prefixes_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  subst.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_1_split_goal_2 : p014_all_prefixes_entail_wit_1_split_goal_2.
Proof.
  pre_process.
  subst.
  unfold valid_string, all_ascii, string_length in *.
  lia.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_1_split_goal_spatial : p014_all_prefixes_entail_wit_1_split_goal_spatial.
Proof.
  pre_process.
Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_1 : p014_all_prefixes_entail_wit_1.
Proof.
  right.
Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_2 : p014_all_prefixes_entail_wit_2.
Proof.
  right.
Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_3_split_goal_1 : p014_all_prefixes_entail_wit_3_split_goal_1.
Proof.
  pre_process.
  apply PreH8.
  lia.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_3_split_goal_2 : p014_all_prefixes_entail_wit_3_split_goal_2.
Proof.
  pre_process.
  subst.
  rewrite Z.sub_0_l.
Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_3_split_goal_3 : p014_all_prefixes_entail_wit_3_split_goal_3.
Proof.
  pre_process.
  unfold valid_string, all_ascii in PreH2.
  destruct PreH2 as [Hascii _].
  unfold all_ascii.
  intros idx Hidx.
  apply Hascii.
  rewrite <- PreH4.
  rewrite Zlength_sublist; lia.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_3_split_goal_spatial : p014_all_prefixes_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_3 : p014_all_prefixes_entail_wit_3.
Proof.
  right.
Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_4_split_goal_1 : p014_all_prefixes_entail_wit_4_split_goal_1.
Proof.
  pre_process.
  split.
  - assert (0 = i \/ 0 < i) by lia.
    destruct H.
    + subst i. simpl in PreH11. exact PreH11.
    + apply PreH12. lia.
  - replace (((i + 1) - 1) + 1) with (i + 1) by lia.
    exact PreH11.
Qed.

Lemma proof_of_p014_all_prefixes_entail_wit_4_split_goal_spatial : p014_all_prefixes_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_p014_all_prefixes_entail_wit_4 : p014_all_prefixes_entail_wit_4.
Proof.
  right.
Abort.

Lemma proof_of_p014_all_prefixes_return_wit_1_split_goal_1 : p014_all_prefixes_return_wit_1_split_goal_1.
Proof.
  pre_process.
  split.
  - assert (0 = 0 /\ 0 < i_2) by lia.
    destruct H as [_ Hlt].
    apply PreH8; lia.
  - replace (((string_length str0) - 1) + 1) with (string_length str0) by lia.
    apply PreH8.
    rewrite <- PreH4.
    lia.
Qed.

Lemma proof_of_p014_all_prefixes_return_wit_1_split_goal_2 : p014_all_prefixes_return_wit_1_split_goal_2.
Proof.
  pre_process.
Abort.

Lemma proof_of_p014_all_prefixes_return_wit_1_split_goal_spatial : p014_all_prefixes_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_p014_all_prefixes_return_wit_1 : p014_all_prefixes_return_wit_1.
Proof.
  right.
Abort.

Lemma proof_of_p014_all_prefixes_partial_solve_wit_2_pure_split_goal_1 : p014_all_prefixes_partial_solve_wit_2_pure_split_goal_1.
Proof.
  pre_process.
  subst.
  unfold valid_string, all_ascii, string_length in *.
  lia.
Qed.

Lemma proof_of_p014_all_prefixes_partial_solve_wit_2_pure : p014_all_prefixes_partial_solve_wit_2_pure.
Proof.
  right.
Abort.
