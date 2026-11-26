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
From SimpleC.EE.CAV.verify_20260717_14034416650_p071_triangle_area Require Import p071_triangle_area_goal.
From SimpleC.EE.CAV.verify_20260717_14034416650_p071_triangle_area Require Import p071_triangle_area_proof_auto.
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
  unfold triangle_area_safety_wit_10.
  left.
  intros.
  entailer!.
  unfold problem_71_pre_z in PreH4.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_11 : triangle_area_safety_wit_11.
Proof.
  unfold triangle_area_safety_wit_11.
  left.
  intros.
  entailer!.
  unfold problem_71_pre_z in PreH5.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_12 : triangle_area_safety_wit_12.
Proof.
  unfold triangle_area_safety_wit_12.
  left.
  intros.
  entailer!.
  unfold problem_71_pre_z in PreH6.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_19 : triangle_area_safety_wit_19.
Proof.
  unfold triangle_area_safety_wit_19.
  left.
  intros.
  entailer!.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_20 : triangle_area_safety_wit_20.
Proof.
  unfold triangle_area_safety_wit_20.
  left.
  intros.
  entailer!.
  unfold problem_71_pre_z in PreH7.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_28 : triangle_area_safety_wit_28.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hheron]]]]]]]]]]]].
    unfold heron_radicand_71_z in Hheron.
    exact (proj2 Hheron).
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hheron]]]]]]]]]]]].
    unfold heron_radicand_71_z in Hheron.
    exact (proj1 Hheron).
Qed.

Lemma proof_of_triangle_area_safety_wit_29 : triangle_area_safety_wit_29.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Htriple _]]]]]]]]]]]].
    exact (proj2 Htriple).
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Htriple _]]]]]]]]]]]].
    exact (proj1 Htriple).
Qed.

Lemma proof_of_triangle_area_safety_wit_30 : triangle_area_safety_wit_30.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hdouble _]]]]]]]]]]].
    exact (proj2 Hdouble).
  - dump_pre_spatial.
    unfold problem_71_pre_z in PreH7.
    destruct PreH7 as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [Hdouble _]]]]]]]]]]].
    exact (proj1 Hdouble).
Qed.

Lemma proof_of_triangle_area_return_wit_1 : triangle_area_return_wit_1.
Proof.
  unfold triangle_area_return_wit_1.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z.
  left.
  split.
  - lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_2 : triangle_area_return_wit_2.
Proof.
  unfold triangle_area_return_wit_2.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_3 : triangle_area_return_wit_3.
Proof.
  unfold triangle_area_return_wit_3.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_4 : triangle_area_return_wit_4.
Proof.
  unfold triangle_area_return_wit_4.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_5 : triangle_area_return_wit_5.
Proof.
  unfold triangle_area_return_wit_5.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_6 : triangle_area_return_wit_6.
Proof.
  unfold triangle_area_return_wit_6.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_7 : triangle_area_return_wit_7.
Proof.
  unfold triangle_area_return_wit_7.
  left.
  intros.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    lia.
  - reflexivity.
Qed.
