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
From SimpleC.EE.CAV.verify_20260713_03472613519_p153_Strongest_Extension Require Import p153_Strongest_Extension_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p153_Strongest_Extension.
Local Open Scope sac.

Lemma proof_of_extension_strength_safety_wit_6 : extension_strength_safety_wit_6.
Proof.
  left.
  pre_process.
  apply _derivable1_andp_intros.
  all: apply derivable1s_coq_prop_r.
  all: unfold strength_scan_state_153 in PreH12; lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_14 : extension_strength_safety_wit_14.
Proof.
  left.
  pre_process.
  apply _derivable1_andp_intros.
  all: apply derivable1s_coq_prop_r.
  all: unfold strength_scan_state_153 in PreH14; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split.
    + unfold strength_scan_state_153.
      split.
      * assert (Hlen : 0 <= string_length str) by apply string_length_nonneg.
        lia.
      * replace (sublist 0 0 str) with (@nil Z) by
          (symmetry; apply Zsublist_nil; lia).
        simpl.
        split; [reflexivity | lia].
    + subst retval.
      apply string_length_nonneg.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_1 : extension_strength_entail_wit_2_1.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold strength_scan_state_153 in *.
    destruct PreH15 as [[Hj0 Hjn] [Hstrength Hbound]].
    assert (Hchar : Znth j (c_string str) 0 = Znth j str 0).
    { apply c_string_Znth_inside. lia. }
    assert (Hsnoc :
      forall l a, extension_strength_z (l ++ a :: nil) =
                  extension_strength_z l + char_strength_delta_153 a).
    {
      induction l as [|x xs IH]; intros a; simpl.
      - lia.
      - rewrite IH. lia.
    }
    replace (extension_strength_z (sublist 0 (j + 1) str))
      with (strength - 1).
    + repeat split; lia.
    + assert (Hjlt : 0 <= j < Zlength str) by (unfold string_length in *; lia).
      rewrite helper_sublist_snoc_Z with (d := 0); [| exact Hjlt].
      rewrite <- Hchar.
      rewrite Hsnoc.
      rewrite Hstrength.
      unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
      rewrite Z.leb_le by lia.
      rewrite Z.leb_gt by lia.
      rewrite Z.leb_le by lia.
      rewrite Z.leb_le by lia.
      simpl.
      lia.
  - cancel emp.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_2 : extension_strength_entail_wit_2_2.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply derivable1s_coq_prop_r.
      unfold strength_scan_state_153 in *.
      destruct PreH15 as [[Hj0 Hjn] [Hstrength Hbound]].
      assert (Hchar : Znth j (c_string str) 0 = Znth j str 0).
      { apply c_string_Znth_inside. lia. }
      assert (Hsnoc :
        forall l a, extension_strength_z (l ++ a :: nil) =
                    extension_strength_z l + char_strength_delta_153 a).
      {
        induction l as [|x xs IH]; intros a; simpl.
        - lia.
        - rewrite IH. lia.
      }
      replace (extension_strength_z (sublist 0 (j + 1) str))
        with strength.
      * repeat split; lia.
      * assert (Hjlt : 0 <= j < Zlength str) by (unfold string_length in *; lia).
        rewrite helper_sublist_snoc_Z with (d := 0); [| exact Hjlt].
        rewrite <- Hchar.
        rewrite Hsnoc.
        rewrite Hstrength.
        unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_gt by lia.
        simpl.
        lia.
    + apply derivable1s_coq_prop_r.
      pose proof (c_string_char_bound str j PreH7 ltac:(split; lia)) as Hbound_char.
      lia.
  - cancel emp.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_3 : extension_strength_entail_wit_2_3.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold strength_scan_state_153 in *.
    destruct PreH14 as [[Hj0 Hjn] [Hstrength Hbound]].
    assert (Hchar : Znth j (c_string str) 0 = Znth j str 0).
    { apply c_string_Znth_inside. lia. }
    assert (Hsnoc :
      forall l a, extension_strength_z (l ++ a :: nil) =
                  extension_strength_z l + char_strength_delta_153 a).
    {
      induction l as [|x xs IH]; intros a; simpl.
      - lia.
      - rewrite IH. lia.
    }
    replace (extension_strength_z (sublist 0 (j + 1) str))
      with (strength + 1).
    + repeat split; lia.
    + assert (Hjlt : 0 <= j < Zlength str) by (unfold string_length in *; lia).
      rewrite helper_sublist_snoc_Z with (d := 0); [| exact Hjlt].
      rewrite <- Hchar.
      rewrite Hsnoc.
      rewrite Hstrength.
      unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
      rewrite Z.leb_le by lia.
      rewrite Z.leb_le by lia.
      rewrite Z.leb_gt by lia.
      simpl.
      lia.
  - cancel emp.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_4 : extension_strength_entail_wit_2_4.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold strength_scan_state_153 in *.
    destruct PreH14 as [[Hj0 Hjn] [Hstrength Hbound]].
    assert (Hchar : Znth j (c_string str) 0 = Znth j str 0).
    { apply c_string_Znth_inside. lia. }
    assert (Hsnoc :
      forall l a, extension_strength_z (l ++ a :: nil) =
                  extension_strength_z l + char_strength_delta_153 a).
    {
      induction l as [|x xs IH]; intros a; simpl.
      - lia.
      - rewrite IH. lia.
    }
    replace (extension_strength_z (sublist 0 (j + 1) str))
      with strength.
    + repeat split; lia.
    + assert (Hjlt : 0 <= j < Zlength str) by (unfold string_length in *; lia).
      rewrite helper_sublist_snoc_Z with (d := 0); [| exact Hjlt].
      rewrite <- Hchar.
      rewrite Hsnoc.
      rewrite Hstrength.
      unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
      rewrite Z.leb_le by lia.
      rewrite Z.leb_gt by lia.
      rewrite Z.leb_gt by lia.
      simpl.
      lia.
  - cancel emp.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_5 : extension_strength_entail_wit_2_5.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply _derivable1_andp_intros.
    + apply derivable1s_coq_prop_r.
      unfold strength_scan_state_153 in *.
      destruct PreH13 as [[Hj0 Hjn] [Hstrength Hbound]].
      assert (Hchar : Znth j (c_string str) 0 = Znth j str 0).
      { apply c_string_Znth_inside. lia. }
      assert (Hsnoc :
        forall l a, extension_strength_z (l ++ a :: nil) =
                    extension_strength_z l + char_strength_delta_153 a).
      {
        induction l as [|x xs IH]; intros a; simpl.
        - lia.
        - rewrite IH. lia.
      }
      replace (extension_strength_z (sublist 0 (j + 1) str))
        with strength.
      * repeat split; lia.
      * assert (Hjlt : 0 <= j < Zlength str) by (unfold string_length in *; lia).
        rewrite helper_sublist_snoc_Z with (d := 0); [| exact Hjlt].
        rewrite <- Hchar.
        rewrite Hsnoc.
        rewrite Hstrength.
        unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        simpl.
        lia.
    + apply derivable1s_coq_prop_r.
      pose proof (c_string_char_bound str j PreH5 ltac:(split; lia)) as Hbound_char.
      lia.
  - cancel emp.
Qed.

Lemma proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Proof.
  right.
  pre_process.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r.
    unfold strength_scan_state_153 in PreH11.
    destruct PreH11 as [[Hj0 Hjn] [Hstrength Hbound]].
    assert (j = string_length str) by lia.
    subst j.
    subst n.
    rewrite Hstrength.
    rewrite sublist_self by apply string_length_nonneg.
    reflexivity.
  - cancel emp.
Qed.
