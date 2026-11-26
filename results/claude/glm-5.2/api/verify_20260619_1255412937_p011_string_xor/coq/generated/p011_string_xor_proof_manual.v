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
From SimpleC.EE.CAV.verify_20260619_1255412937_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Ltac solve_pures := try dump_pre_spatial; try solve [lia | auto].

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process. prop_apply (CharArray.full_Zlength retval (na + 1) l). Intros.
  Right. Exists l. split_pure_spatial; [cancel|split_pures; solve_pures].
Qed.
Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process. prop_apply (CharArray.full_Zlength retval (nb + 1) l). Intros.
  Left. Exists l. split_pure_spatial; [cancel|split_pures; solve_pures].
Qed.

Ltac loop_common idx Hcmp Hprev inner_tac :=
  split_pure_spatial;
  [ cancel
  | split_pures; try solve_pures;
    [ rewrite Zlength_replace_Znth; lia
    | intros k Hk; destruct (Z.eq_dec k idx) as [->|Hne];
      [ inner_tac; split; [exact Hcmp|rewrite Znth_replace_Znth_Same by lia; reflexivity]
      | assert (Hki: 0 <= k < idx) by lia; specialize (Hprev k Hki); rewrite Znth_replace_Znth_Diff by lia; exact Hprev ] ] ].

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof. pre_process. Left. Exists (replace_Znth i 48 out_all_2). loop_common i H H16 ltac:(left). Qed.
Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof. pre_process. Right. Exists (replace_Znth i 48 out_all_2). loop_common i H H16 ltac:(left). Qed.
Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof. pre_process. Left. Exists (replace_Znth i 49 out_all_2). loop_common i H H16 ltac:(right). Qed.
Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof. pre_process. Right. Exists (replace_Znth i 49 out_all_2). loop_common i H H16 ltac:(right). Qed.

Lemma proof_of_p011_string_xor_entail_wit_4_1 : p011_string_xor_entail_wit_4_1.
Proof. pre_process. Left. Exists out_all_2. split_pure_spatial; [cancel|split_pures; try solve_pures; Show]. Abort.
Lemma proof_of_p011_string_xor_entail_wit_4_2 : p011_string_xor_entail_wit_4_2.
Proof. pre_process. Right. Exists out_all_2. split_pure_spatial; [cancel|split_pures; solve_pures]. Qed.

Lemma proof_of_p011_string_xor_entail_wit_5_1 : p011_string_xor_entail_wit_5_1.
Proof.
  pre_process. Left. Exists (sublist 0 nb out_all).
  split_pure_spatial.
  - admit.
  - admit.
Admitted.
Lemma proof_of_p011_string_xor_entail_wit_5_2 : p011_string_xor_entail_wit_5_2.
Proof.
  pre_process. Right. Exists (sublist 0 na out_all).
  split_pure_spatial.
  - admit.
  - admit.
Admitted.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof. pre_process. Left. Exists out_l_2 nb. split_pure_spatial; [cancel|split_pures; solve_pures]. Qed.
Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof. pre_process. Right. Exists out_l_2 na. split_pure_spatial; [cancel|split_pures; solve_pures]. Qed.
