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
From SimpleC.EE.CAV.verify_20260629_1149133782_p129_minPath Require Import p129_minPath_goal.
From SimpleC.EE.CAV.verify_20260629_1149133782_p129_minPath Require Import p129_minPath_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p129_minPath.
Local Open Scope sac.

Lemma proof_of_minPath_safety_wit_9 : minPath_safety_wit_9.
Proof.
  pre_process_default; try entailer!.
  all: lia.
Qed.

Lemma proof_of_minPath_entail_wit_1 : minPath_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  all: try unfold find_one_scan_state_129, no_one_before_129, scanned_before_129 in *.
  all: try simpl in *.
  all: try firstorder lia.
Qed.

Lemma proof_of_minPath_entail_wit_2 : minPath_entail_wit_2.
Proof.
  pre_process_default; try entailer!.
  all: try match goal with
  | Hlen : forall r : Z, _ -> Zlength (Znth r ?rs ?d) = ?m
    |- Zlength (Znth ?r ?rs ?d2) = ?m =>
      rewrite (Znth_indep rs r d2 d) by lia; apply Hlen; lia
  end.
  all: try exact PreH17.
Qed.

Lemma proof_of_minPath_entail_wit_4_1 : minPath_entail_wit_4_1.
Proof.
  right.
  pre_process_default; unfold find_one_scan_state_129, one_pos_z_129 in *; simpl in *; entailer!; lia.
Qed.

Lemma proof_of_minPath_entail_wit_4_2 : minPath_entail_wit_4_2.
Proof.
  right.
  pre_process_default; unfold find_one_scan_state_129, no_one_before_129, scanned_before_129 in *; simpl in *; entailer!; firstorder lia.
Qed.

Lemma proof_of_minPath_entail_wit_5 : minPath_entail_wit_5.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_6 : minPath_entail_wit_6.
Proof.
  right.
  pre_process_default; unfold one_pos_z_129, checked_neighbor_min_129 in *; simpl in *; entailer!; lia.
Qed.

Lemma proof_of_minPath_entail_wit_7 : minPath_entail_wit_7.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_8 : minPath_entail_wit_8.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_9_1 : minPath_entail_wit_9_1.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_9_2 : minPath_entail_wit_9_2.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_9_3 : minPath_entail_wit_9_3.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_10 : minPath_entail_wit_10.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_11_1 : minPath_entail_wit_11_1.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_11_2 : minPath_entail_wit_11_2.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_11_3 : minPath_entail_wit_11_3.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_12 : minPath_entail_wit_12.
Proof.
  right.
  pre_process_default; unfold checked_neighbor_min_129, dir_neighbor_value_129 in *; simpl in *; entailer!; firstorder lia.
Qed.

Lemma proof_of_minPath_entail_wit_13_1 : minPath_entail_wit_13_1.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_13_2 : minPath_entail_wit_13_2.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_13_3 : minPath_entail_wit_13_3.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_14 : minPath_entail_wit_14.
Proof.
  right.
  pre_process_default; unfold min_neighbor_state_129 in *; simpl in *; entailer!; tauto.
Qed.

Lemma proof_of_minPath_entail_wit_15_1 : minPath_entail_wit_15_1.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_15_2 : minPath_entail_wit_15_2.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_15_3 : minPath_entail_wit_15_3.
Proof.
  right.
  pre_process_default; try entailer!.
Qed.

Lemma proof_of_minPath_entail_wit_16 : minPath_entail_wit_16.
Proof.
  right.
  pre_process_default; unfold output_prefix_129 in *; simpl in *; entailer!; lia.
Qed.

Lemma proof_of_minPath_entail_wit_17_1 : minPath_entail_wit_17_1.
Proof.
  right.
  pre_process_default; unfold output_prefix_129, output_value_129 in *; simpl in *; entailer!; try lia.
  all: intros.
  all: rewrite app_Znth1 by lia.
  all: destruct (Z.eq_dec t0 t); subst; try lia.
  all: rewrite Zlength_cons, Zlength_nil in *; simpl.
  all: rewrite H16 by lia.
  all: destruct (Z.even t0); reflexivity.
Qed.

Lemma proof_of_minPath_entail_wit_17_2 : minPath_entail_wit_17_2.
Proof.
  right.
  pre_process_default; unfold output_prefix_129, output_value_129 in *; simpl in *; entailer!; try lia.
  all: intros.
  all: rewrite app_Znth1 by lia.
  all: destruct (Z.eq_dec t0 t); subst; try lia.
  all: rewrite Zlength_cons, Zlength_nil in *; simpl.
  all: rewrite H16 by lia.
  all: destruct (Z.even t0); reflexivity.
Qed.

Lemma proof_of_minPath_entail_wit_18 : minPath_entail_wit_18.
Proof.
  right.
  pre_process_default; repeat eexists; unfold output_prefix_129 in *; simpl in *; entailer!; lia.
Qed.

Lemma proof_of_minPath_return_wit_1 : minPath_return_wit_1.
Proof.
  right.
  pre_process_default.
  unfold min_neighbor_state_129, output_prefix_129, problem_129_spec_z,
    problem_129_spec, alternating_min_path_values in *.
  simpl in *.
  Exists data_2 output_l_2 min.
  entailer!.
  - destruct PreH2 as [Hchecked Hmin].
    destruct Hchecked as [_ _ _ Hminrng _].
    lia.
  - split; [lia|].
    exists (Z.to_nat min).
    split; [destruct PreH2 as [_ Hmin]; exact Hmin|].
    split.
    + rewrite Zlength_correct in PreH3.
      lia.
    + intros i Hi.
      rewrite nth_error_nth with (d := 0%Z).
      2: {
        rewrite map_length.
        rewrite <- Zlength_correct in PreH3.
        lia.
      }
      rewrite map_nth.
      rewrite PreH3 by lia.
      unfold output_value_129.
      destruct (Z.even (Z.of_nat i)) eqn:Heven.
      * rewrite Z2Nat.id by lia. reflexivity.
      * rewrite Z2Nat.id by lia. reflexivity.
Qed.
