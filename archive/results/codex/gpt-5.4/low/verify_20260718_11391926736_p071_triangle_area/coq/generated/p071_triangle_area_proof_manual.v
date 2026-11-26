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
From SimpleC.EE.CAV.verify_20260718_11391926736_p071_triangle_area Require Import p071_triangle_area_goal.
From SimpleC.EE.CAV.verify_20260718_11391926736_p071_triangle_area Require Import p071_triangle_area_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p071_triangle_area.
Local Open Scope sac.

Lemma proof_of_triangle_area_safety_wit_10_split_goal_1 : triangle_area_safety_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_10_split_goal_2 : triangle_area_safety_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_10 : triangle_area_safety_wit_10.
Proof.
  left.
  pre_process.
  entailer!.
  pose proof PreH4 as Hpre.
  unfold problem_71_pre_z in Hpre.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_11_split_goal_1 : triangle_area_safety_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_11_split_goal_2 : triangle_area_safety_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_11 : triangle_area_safety_wit_11.
Proof.
  left.
  pre_process.
  entailer!.
  pose proof PreH5 as Hpre.
  unfold problem_71_pre_z in Hpre.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_12_split_goal_1 : triangle_area_safety_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_12_split_goal_2 : triangle_area_safety_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_12 : triangle_area_safety_wit_12.
Proof.
  left.
  pre_process.
  entailer!.
  pose proof PreH6 as Hpre.
  unfold problem_71_pre_z in Hpre.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_19_split_goal_1 : triangle_area_safety_wit_19_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_19_split_goal_2 : triangle_area_safety_wit_19_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_19 : triangle_area_safety_wit_19.
Proof.
  left.
  pre_process.
  entailer!.
  pose proof PreH7 as Hpre.
  unfold problem_71_pre_z in Hpre.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_20_split_goal_1 : triangle_area_safety_wit_20_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_20_split_goal_2 : triangle_area_safety_wit_20_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_20 : triangle_area_safety_wit_20.
Proof.
  left.
  pre_process.
  entailer!.
  pose proof PreH7 as Hpre.
  unfold problem_71_pre_z in Hpre.
  lia.
Qed.

Lemma proof_of_triangle_area_safety_wit_28_split_goal_1 : triangle_area_safety_wit_28_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_28_split_goal_2 : triangle_area_safety_wit_28_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_28 : triangle_area_safety_wit_28.
Proof.
  left.
  pre_process.
  entailer!.
  - replace ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
      (a_pre - b_pre + c_pre) * (a_pre + b_pre - c_pre))
      with (heron_radicand_71_z a_pre b_pre c_pre).
    2:{ unfold heron_radicand_71_z. ring. }
    pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hrad]]]]]]]]]]]].
    destruct Hrad as [Hrad_lo _].
    exact Hrad_lo.
  - replace ((a_pre + b_pre + c_pre) * (- a_pre + b_pre + c_pre) *
      (a_pre - b_pre + c_pre) * (a_pre + b_pre - c_pre))
      with (heron_radicand_71_z a_pre b_pre c_pre).
    2:{ unfold heron_radicand_71_z. ring. }
    pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hrad]]]]]]]]]]]].
    destruct Hrad as [_ Hrad_hi].
    exact Hrad_hi.
Qed.

Lemma proof_of_triangle_area_safety_wit_29_split_goal_1 : triangle_area_safety_wit_29_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_29_split_goal_2 : triangle_area_safety_wit_29_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_29 : triangle_area_safety_wit_29.
Proof.
  left.
  pre_process.
  entailer!.
  - pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hprod]]]]]]]]]]].
    destruct Hprod as [_ Hprod_hi].
    exact Hprod_hi.
  - pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hprod]]]]]]]]]]].
    destruct Hprod as [Hprod_lo _].
    exact Hprod_lo.
Qed.

Lemma proof_of_triangle_area_safety_wit_30_split_goal_1 : triangle_area_safety_wit_30_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_30_split_goal_2 : triangle_area_safety_wit_30_split_goal_2.
Proof. Abort.

Lemma proof_of_triangle_area_safety_wit_30 : triangle_area_safety_wit_30.
Proof.
  left.
  pre_process.
  entailer!.
  - pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hprod]]]]]]]]]].
    destruct Hprod as [_ Hprod_hi].
    exact Hprod_hi.
  - pose proof PreH7 as Hpre.
    unfold problem_71_pre_z in Hpre.
    destruct Hpre as
      [_ [_ [_ [_ [_ [_ [_ [_ [_ [_ Hprod]]]]]]]]]].
    destruct Hprod as [Hprod_lo _].
    exact Hprod_lo.
Qed.

Lemma proof_of_triangle_area_return_wit_1_split_goal_1 : triangle_area_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_1 : triangle_area_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z, heron_radicand_71_z.
  left.
  split.
  - repeat split; nia.
  - ring.
Qed.

Lemma proof_of_triangle_area_return_wit_2_split_goal_1 : triangle_area_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_2 : triangle_area_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [_ [_ [_ [_ [Hac Hbc]]]]].
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_3_split_goal_1 : triangle_area_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_3 : triangle_area_return_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [_ [_ [_ [Hab _]]]].
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_4_split_goal_1 : triangle_area_return_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_4 : triangle_area_return_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [_ [_ [_ [_ [_ Hbc]]]]].
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_5_split_goal_1 : triangle_area_return_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_5 : triangle_area_return_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [_ [Hb _]].
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_6_split_goal_1 : triangle_area_return_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_6 : triangle_area_return_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [Ha _].
    lia.
  - reflexivity.
Qed.

Lemma proof_of_triangle_area_return_wit_7_split_goal_1 : triangle_area_return_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_triangle_area_return_wit_7 : triangle_area_return_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_71_spec_z, valid_triangle_71_z.
  right.
  split.
  - intros Hvalid.
    destruct Hvalid as [_ [_ [Hc _]]].
    lia.
  - reflexivity.
Qed.
