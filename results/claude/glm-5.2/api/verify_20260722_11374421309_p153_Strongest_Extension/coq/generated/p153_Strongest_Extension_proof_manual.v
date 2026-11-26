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
From SimpleC.EE.CAV.verify_20260722_11374421309_p153_Strongest_Extension Require Import p153_Strongest_Extension_goal.
From SimpleC.EE.CAV.verify_20260722_11374421309_p153_Strongest_Extension Require Import p153_Strongest_Extension_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p153_Strongest_Extension.
Local Open Scope sac.

(* ===== Helper lemmas for extension_strength_z ===== *)

Lemma es_z_cons : forall a l,
  extension_strength_z (a :: l) = char_strength_delta_153 a + extension_strength_z l.
Proof. reflexivity. Qed.

Lemma es_z_nil : extension_strength_z nil = 0.
Proof. reflexivity. Qed.

Lemma es_z_app : forall l1 l2,
  extension_strength_z (l1 ++ l2) = extension_strength_z l1 + extension_strength_z l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2.
  - reflexivity.
  - replace ((a :: l1) ++ l2) with (a :: (l1 ++ l2)) by reflexivity.
    rewrite es_z_cons, es_z_cons, IH. lia.
Qed.

Lemma es_z_singleton : forall a,
  extension_strength_z (a :: nil) = char_strength_delta_153 a.
Proof. intros. rewrite es_z_cons, es_z_nil. lia. Qed.

Lemma es_z_sublist_succ : forall (s : list Z) j,
  0 <= j < Zlength s ->
  extension_strength_z (sublist 0 (j + 1) s) =
  extension_strength_z (sublist 0 j s) + char_strength_delta_153 (Znth j s 0).
Proof.
  intros s j Hj.
  rewrite helper_sublist_snoc_Z with (d := 0) by lia.
  rewrite es_z_app, es_z_singleton. lia.
Qed.

Lemma sublist_0_Zlength : forall (l : list Z), sublist 0 (Zlength l) l = l.
Proof.
  intros l. unfold sublist.
  rewrite Zlength_correct, Nat2Z.id, firstn_all.
  cbn [Z.to_nat skipn]. reflexivity.
Qed.

(* char_strength_delta_153 on each character range *)
Lemma csd_lower : forall c, 97 <= c -> c <= 122 -> char_strength_delta_153 c = -1.
Proof.
  intros c Hlo Hhi. unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  assert (E1 : Z.leb 65 c = true) by (apply Z.leb_le; lia).
  assert (E2 : Z.leb c 90 = false) by (apply Z.leb_gt; lia).
  assert (E3 : Z.leb 97 c = true) by (apply Z.leb_le; lia).
  assert (E4 : Z.leb c 122 = true) by (apply Z.leb_le; lia).
  rewrite E1, E2, E3, E4. simpl. lia.
Qed.

Lemma csd_upper : forall c, 65 <= c -> c <= 90 -> char_strength_delta_153 c = 1.
Proof.
  intros c H1 H2. unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  assert (E1 : Z.leb 65 c = true) by (apply Z.leb_le; lia).
  assert (E2 : Z.leb c 90 = true) by (apply Z.leb_le; lia).
  assert (E3 : Z.leb 97 c = false) by (apply Z.leb_gt; lia).
  rewrite E1, E2, E3. simpl. lia.
Qed.

Lemma csd_above : forall c, 123 <= c -> char_strength_delta_153 c = 0.
Proof.
  intros c H. unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  assert (E1 : Z.leb 65 c = true) by (apply Z.leb_le; lia).
  assert (E2 : Z.leb c 90 = false) by (apply Z.leb_gt; lia).
  assert (E3 : Z.leb 97 c = true) by (apply Z.leb_le; lia).
  assert (E4 : Z.leb c 122 = false) by (apply Z.leb_gt; lia).
  rewrite E1, E2, E3, E4. simpl. lia.
Qed.

Lemma csd_mid : forall c, 91 <= c -> c <= 96 -> char_strength_delta_153 c = 0.
Proof.
  intros c H1 H2. unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  assert (E1 : Z.leb 65 c = true) by (apply Z.leb_le; lia).
  assert (E2 : Z.leb c 90 = false) by (apply Z.leb_gt; lia).
  assert (E3 : Z.leb 97 c = false) by (apply Z.leb_gt; lia).
  rewrite E1, E2, E3. simpl. lia.
Qed.

Lemma csd_below : forall c, c < 65 -> char_strength_delta_153 c = 0.
Proof.
  intros c H. unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  assert (E1 : Z.leb 65 c = false) by (apply Z.leb_gt; lia).
  assert (E3 : Z.leb 97 c = false) by (apply Z.leb_gt; lia).
  rewrite E1, E3. simpl. lia.
Qed.

(* Centralized loop-step: from strength_scan_state at j to j+1 with delta *)
Lemma strength_scan_step : forall str j strength chr delta,
  0 <= j < string_length str ->
  strength = extension_strength_z (sublist 0 j str) ->
  - j <= strength <= j ->
  chr = Znth j (c_string str) 0 ->
  char_strength_delta_153 chr = delta ->
  -1 <= delta <= 1 ->
  strength_scan_state_153 str (j + 1) (strength + delta).
Proof.
  intros str j strength chr delta Hj Hseq Hsrange Hchr Hdelta Hdrange.
  unfold strength_scan_state_153.
  assert (Hj' : 0 <= j < Zlength str) by (unfold string_length in *; lia).
  repeat split; try lia.
  - rewrite es_z_sublist_succ by (exact Hj').
    rewrite Hseq.
    assert (Hc : Znth j str 0 = Znth j (c_string str) 0)
      by (symmetry; apply c_string_Znth_inside; unfold string_length in *; lia).
    rewrite Hc, <- Hchr, Hdelta. lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_1 : extension_strength_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_2 : extension_strength_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_6 : extension_strength_safety_wit_6.
Proof.
  pre_process_default; try entailer!.
  all: split_pures; dump_pre_spatial; unfold strength_scan_state_153 in *; lia.
Qed.


Lemma proof_of_extension_strength_safety_wit_14_split_goal_1 : extension_strength_safety_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_14_split_goal_2 : extension_strength_safety_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_14 : extension_strength_safety_wit_14.
Proof.
  pre_process_default; try entailer!.
  all: split_pures; dump_pre_spatial; unfold strength_scan_state_153 in *; lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_1_split_goal_1 : extension_strength_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_1_split_goal_2 : extension_strength_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  unfold strength_scan_state_153.
  repeat split; try lia; try reflexivity.
  pose proof (string_length_nonneg str). lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_2_1_split_goal_1 : extension_strength_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_1 : extension_strength_entail_wit_2_1.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq Hsr]] end.
  apply (strength_scan_step str j strength (Znth j (c_string str) 0) -1).
  - unfold string_length in *. lia.
  - exact Heq.
  - exact Hsr.
  - reflexivity.
  - apply csd_lower; [ assumption | assumption ].
  - lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_2_2_split_goal_1 : extension_strength_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_2 : extension_strength_entail_wit_2_2.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq Hsr]] end.
  replace strength with (strength + 0) by lia.
  apply (strength_scan_step str j strength (Znth j (c_string str) 0) 0).
  - unfold string_length in *. lia.
  - exact Heq.
  - exact Hsr.
  - reflexivity.
  - apply csd_above; lia.
  - lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_2_3_split_goal_1 : extension_strength_entail_wit_2_3_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_3 : extension_strength_entail_wit_2_3.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq Hsr]] end.
  apply (strength_scan_step str j strength (Znth j (c_string str) 0) 1).
  - unfold string_length in *. lia.
  - exact Heq.
  - exact Hsr.
  - reflexivity.
  - apply csd_upper; [ assumption | assumption ].
  - lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_2_4_split_goal_1 : extension_strength_entail_wit_2_4_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_4 : extension_strength_entail_wit_2_4.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq Hsr]] end.
  replace strength with (strength + 0) by lia.
  apply (strength_scan_step str j strength (Znth j (c_string str) 0) 0).
  - unfold string_length in *. lia.
  - exact Heq.
  - exact Hsr.
  - reflexivity.
  - apply csd_mid; [ lia | lia ].
  - lia.
Qed.


Lemma proof_of_extension_strength_entail_wit_2_5_split_goal_1 : extension_strength_entail_wit_2_5_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_5 : extension_strength_entail_wit_2_5.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq Hsr]] end.
  replace strength with (strength + 0) by lia.
  apply (strength_scan_step str j strength (Znth j (c_string str) 0) 0).
  - unfold string_length in *. lia.
  - exact Heq.
  - exact Hsr.
  - reflexivity.
  - apply csd_below; lia.
  - lia.
Qed.


Lemma proof_of_extension_strength_return_wit_1_split_goal_1 : extension_strength_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Proof.
  pre_process_default; try entailer!.
  split_pures; dump_pre_spatial; try assumption; try lia.
  match goal with H : strength_scan_state_153 str j strength |- _ => unfold strength_scan_state_153 in H; destruct H as [_ [Heq _]] end.
  rewrite Heq.
  assert (Hj : j = string_length str) by lia.
  rewrite Hj. unfold string_length. rewrite sublist_0_Zlength. reflexivity.
Qed.


Lemma proof_of_Strongest_Extension_safety_wit_22_split_goal_1 : Strongest_Extension_safety_wit_22_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_22_split_goal_2 : Strongest_Extension_safety_wit_22_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_22 : Strongest_Extension_safety_wit_22.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_safety_wit_23_split_goal_1 : Strongest_Extension_safety_wit_23_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_23_split_goal_2 : Strongest_Extension_safety_wit_23_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_23 : Strongest_Extension_safety_wit_23.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_2_split_goal_spatial : Strongest_Extension_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_1 : Strongest_Extension_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_spatial : Strongest_Extension_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3 : Strongest_Extension_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_4_split_goal_1 : Strongest_Extension_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_4 : Strongest_Extension_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_5_split_goal_1 : Strongest_Extension_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5_split_goal_spatial : Strongest_Extension_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5 : Strongest_Extension_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_spatial : Strongest_Extension_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_7_1_split_goal_1 : Strongest_Extension_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_7_1 : Strongest_Extension_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_7_2_split_goal_1 : Strongest_Extension_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_7_2 : Strongest_Extension_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_8_split_goal_1 : Strongest_Extension_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_8_split_goal_2 : Strongest_Extension_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_8_split_goal_3 : Strongest_Extension_entail_wit_8_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_8 : Strongest_Extension_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_9_split_goal_1 : Strongest_Extension_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_9_split_goal_spatial : Strongest_Extension_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_9 : Strongest_Extension_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_12_split_goal_1 : Strongest_Extension_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_12_split_goal_2 : Strongest_Extension_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_12 : Strongest_Extension_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_spatial : Strongest_Extension_entail_wit_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13 : Strongest_Extension_entail_wit_13.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_15_split_goal_spatial : Strongest_Extension_entail_wit_15_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_15 : Strongest_Extension_entail_wit_15.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_17_split_goal_spatial : Strongest_Extension_entail_wit_17_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_17 : Strongest_Extension_entail_wit_17.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_2_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_2_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_2_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_2_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_2_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_2_pure : Strongest_Extension_partial_solve_wit_2_pure.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_4_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_4_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_4_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_4_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_4_pure : Strongest_Extension_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_11_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_11_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure_split_goal_4 : Strongest_Extension_partial_solve_wit_11_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure_split_goal_5 : Strongest_Extension_partial_solve_wit_11_pure_split_goal_5.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_11_pure : Strongest_Extension_partial_solve_wit_11_pure.
Proof. Admitted. 

