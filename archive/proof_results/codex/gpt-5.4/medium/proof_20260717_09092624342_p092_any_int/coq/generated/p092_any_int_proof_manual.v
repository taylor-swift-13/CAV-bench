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
From SimpleC.EE.CAV.proof_20260717_09092624342_p092_any_int Require Import p092_any_int_goal.
From SimpleC.EE.CAV.proof_20260717_09092624342_p092_any_int Require Import p092_any_int_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p092_any_int.
Local Open Scope sac.

Lemma proof_of_any_int_safety_wit_7 : any_int_safety_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  - unfold problem_92_pre_z in PreH4.
    destruct PreH4 as [_ [_ [_ [_ [_ Hbc]]]]].
    lia.
  - unfold problem_92_pre_z in PreH4.
    destruct PreH4 as [_ [_ [_ [_ [_ Hbc]]]]].
    lia.
Qed.

Lemma proof_of_any_int_safety_wit_8 : any_int_safety_wit_8.
Proof.
  left.
  pre_process.
  entailer!.
  - unfold problem_92_pre_z in PreH5.
    destruct PreH5 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hac _].
    lia.
  - unfold problem_92_pre_z in PreH5.
    destruct PreH5 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hac _].
    lia.
Qed.

Lemma proof_of_any_int_safety_wit_9 : any_int_safety_wit_9.
Proof.
  left.
  pre_process.
  entailer!.
  - unfold problem_92_pre_z in PreH6.
    destruct PreH6 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hab _].
    lia.
  - unfold problem_92_pre_z in PreH6.
    destruct PreH6 as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [_ Htmp].
    destruct Htmp as [Hab _].
    lia.
Qed.

Lemma proof_of_any_int_return_wit_1 : any_int_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split.
  - reflexivity.
  - intros Hm.
    destruct Hm as [Ha [Hb [Hc [Hab | [Hba | Hcab]]]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_2 : any_int_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  left.
  split.
  - reflexivity.
  - assert (Ha1 : a_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH6.
      destruct PreH6 as [Ha0 _].
      destruct Ha0; lia. }
    assert (Hb1 : b_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH6.
      destruct PreH6 as [_ Htmp].
      destruct Htmp as [Hb0 _].
      destruct Hb0; lia. }
    assert (Hc1 : c_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH6.
      destruct PreH6 as [_ Htmp].
      destruct Htmp as [_ Htmp].
      destruct Htmp as [Hc0 _].
      destruct Hc0; lia. }
    repeat split; try assumption.
    right; left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_3 : any_int_return_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  left.
  split.
  - reflexivity.
  - assert (Ha1 : a_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH5.
      destruct PreH5 as [Ha0 _].
      destruct Ha0; lia. }
    assert (Hb1 : b_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH5.
      destruct PreH5 as [_ Htmp].
      destruct Htmp as [Hb0 _].
      destruct Hb0; lia. }
    assert (Hc1 : c_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH5.
      destruct PreH5 as [_ Htmp].
      destruct Htmp as [_ Htmp].
      destruct Htmp as [Hc0 _].
      destruct Hc0; lia. }
    repeat split; try assumption.
    left; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_4 : any_int_return_wit_4.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  left.
  split.
  - reflexivity.
  - assert (Ha1 : a_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH7.
      destruct PreH7 as [Ha0 _].
      destruct Ha0; lia. }
    assert (Hb1 : b_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH7.
      destruct PreH7 as [_ Htmp].
      destruct Htmp as [Hb0 _].
      destruct Hb0; lia. }
    assert (Hc1 : c_is_int_pre = 1).
    { unfold problem_92_pre_z in PreH7.
      destruct PreH7 as [_ Htmp].
      destruct Htmp as [_ Htmp].
      destruct Htmp as [Hc0 _].
      destruct Hc0; lia. }
    repeat split; try assumption.
    right; right; exact PreH1.
Qed.

Lemma proof_of_any_int_return_wit_5 : any_int_return_wit_5.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split.
  - reflexivity.
  - intros Hm.
    destruct Hm as [Ha [Hb [Hc [Hab | [Hba | Hcab]]]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_6 : any_int_return_wit_6.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split.
  - reflexivity.
  - intros Hm.
    destruct Hm as [Ha [Hb [Hc [Hab | [Hba | Hcab]]]]]; lia.
Qed.

Lemma proof_of_any_int_return_wit_7 : any_int_return_wit_7.
Proof.
  left.
  pre_process.
  entailer!.
  unfold problem_92_spec_z, problem_92_math_z.
  right.
  split.
  - reflexivity.
  - intros Hm.
    destruct Hm as [Ha [Hb [Hc [Hab | [Hba | Hcab]]]]]; lia.
Qed.
