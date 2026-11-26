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
From SimpleC.EE.CAV.verify_20260716_10533923259_p071_triangle_area Require Import p071_triangle_area_goal.
From SimpleC.EE.CAV.verify_20260716_10533923259_p071_triangle_area Require Import p071_triangle_area_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p071_triangle_area.
Local Open Scope sac.

Lemma proof_of_triangle_area_safety_wit_10 : triangle_area_safety_wit_10.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_11 : triangle_area_safety_wit_11.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_12 : triangle_area_safety_wit_12.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_19 : triangle_area_safety_wit_19.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_20 : triangle_area_safety_wit_20.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_28 : triangle_area_safety_wit_28.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_29 : triangle_area_safety_wit_29.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_safety_wit_30 : triangle_area_safety_wit_30.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_pre_z, heron_radicand_71_z in *; tauto.
Qed.

Lemma proof_of_triangle_area_return_wit_1 : triangle_area_return_wit_1.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       left; split; [repeat split; lia | compute; reflexivity].
Qed.

Lemma proof_of_triangle_area_return_wit_2 : triangle_area_return_wit_2.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.

Lemma proof_of_triangle_area_return_wit_3 : triangle_area_return_wit_3.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.

Lemma proof_of_triangle_area_return_wit_4 : triangle_area_return_wit_4.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.

Lemma proof_of_triangle_area_return_wit_5 : triangle_area_return_wit_5.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.

Lemma proof_of_triangle_area_return_wit_6 : triangle_area_return_wit_6.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.

Lemma proof_of_triangle_area_return_wit_7 : triangle_area_return_wit_7.
Proof.
  left. pre_process. entailer!.
  all: unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z in *;
       right; split; [|reflexivity];
       intro H; decompose [and] H; lia.
Qed.
