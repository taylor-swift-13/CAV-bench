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
From SimpleC.EE.CAV.verify_20260712_09065924634_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Ltac safety_diff_pure :=
  unfold interval_int_range in *;
  repeat match goal with H: _ /\ _ |- _ => destruct H end;
  repeat match goal with
  | H: forall i, 0 <= i < 2 -> -1000000000 <= Znth i ?l 0 <= 1000000000 |- _ =>
      assert (H0b: -1000000000 <= Znth 0 l 0 <= 1000000000) by (apply H; lia);
      assert (H1b: -1000000000 <= Znth 1 l 0 <= 1000000000) by (apply H; lia)
  end;
  lia.

Ltac prove_safety :=
  pre_process;
  split_pures;
  [ apply dump_spatial_left; safety_diff_pure
  | apply dump_spatial_left; safety_diff_pure ].

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof. prove_safety. Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof. prove_safety. Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof. prove_safety. Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof. prove_safety. Qed.

Lemma proof_of_p127_intersection_safety_wit_21 : p127_intersection_safety_wit_21.
Proof. pre_process. split_pures. 1: apply dump_spatial_left; lia. 2: apply dump_spatial_left; lia. Qed.

Lemma proof_of_p127_intersection_safety_wit_25 : p127_intersection_safety_wit_25.
Proof. pre_process. split_pures. 1: apply dump_spatial_left; lia. 2: apply dump_spatial_left; lia. Qed.

(* Return witness 1: loop exit, return 1 -- requires prime_prefix not available *)
Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof. pre_process. Admitted.

(* Return witness 2: loop body, l % i == 0, return 0 -- requires prime_prefix not available *)
Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof. pre_process. Admitted.

(* Return witness 3: l < 2 branch *)
Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + unfold problem_127_spec. Right. split; [reflexivity |].
      unfold inter_start, inter_end, inter_len.
      unfold problem_127_pre in H2. destruct H2 as [Hs1e1 Hs2e2].
      unfold interval_int_range in H3, H4. destruct H3 as [Hlen1 Hrange1]. destruct H4 as [Hlen2 Hrange2].
      rewrite Z.max_r by lia. rewrite Z.min_l by lia.
      destruct (Z.lt_ge_cases (Znth 1 i1 0 - Znth 0 i1 0) 0).
      left. lia. right. unfold prime_len. intro Hp. destruct Hp as [Hge2 _]. lia.
    + apply dump_spatial_left. reflexivity.
Qed.

(* Return witness 4: l < 2 branch *)
Lemma proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + unfold problem_127_spec. Right. split; [reflexivity |].
      unfold inter_start, inter_end, inter_len.
      unfold problem_127_pre in H2. destruct H2 as [Hs1e1 Hs2e2].
      unfold interval_int_range in H3, H4. destruct H3 as [Hlen1 Hrange1]. destruct H4 as [Hlen2 Hrange2].
      rewrite Z.max_l by lia. rewrite Z.min_l by lia.
      destruct (Z.lt_ge_cases (Znth 1 i1 0 - Znth 0 i2 0) 0).
      left. lia. right. unfold prime_len. intro Hp. destruct Hp as [Hge2 _]. lia.
    + apply dump_spatial_left. reflexivity.
Qed.

(* Return witness 5: l < 2 branch *)
Lemma proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + unfold problem_127_spec. Right. split; [reflexivity |].
      unfold inter_start, inter_end, inter_len.
      unfold problem_127_pre in H2. destruct H2 as [Hs1e1 Hs2e2].
      unfold interval_int_range in H3, H4. destruct H3 as [Hlen1 Hrange1]. destruct H4 as [Hlen2 Hrange2].
      rewrite Z.max_r by lia. rewrite Z.min_r by lia.
      destruct (Z.lt_ge_cases (Znth 1 i2 0 - Znth 0 i1 0) 0).
      left. lia. right. unfold prime_len. intro Hp. destruct Hp as [Hge2 _]. lia.
    + apply dump_spatial_left. reflexivity.
Qed.

(* Return witness 6: l < 2 branch *)
Lemma proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + unfold problem_127_spec. Right. split; [reflexivity |].
      unfold inter_start, inter_end, inter_len.
      unfold problem_127_pre in H2. destruct H2 as [Hs1e1 Hs2e2].
      unfold interval_int_range in H3, H4. destruct H3 as [Hlen1 Hrange1]. destruct H4 as [Hlen2 Hrange2].
      rewrite Z.max_l by lia. rewrite Z.min_r by lia.
      destruct (Z.lt_ge_cases (Znth 1 i2 0 - Znth 0 i2 0) 0).
      left. lia. right. unfold prime_len. intro Hp. destruct Hp as [Hge2 _]. lia.
    + apply dump_spatial_left. reflexivity.
Qed.