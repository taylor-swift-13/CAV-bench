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
From SimpleC.EE.CAV.proof_20260713_02245028434_p153_Strongest_Extension Require Import p153_Strongest_Extension_goal.
From SimpleC.EE.CAV.proof_20260713_02245028434_p153_Strongest_Extension Require Import p153_Strongest_Extension_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p153_Strongest_Extension.
Local Open Scope sac.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_1 : extension_strength_safety_wit_6_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold strength_scan_state_153 in PreH11.
  lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_2 : extension_strength_safety_wit_6_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold strength_scan_state_153 in PreH11.
  lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_6 : extension_strength_safety_wit_6.
Proof.
  left.
  intros.
  entailer!.
  all: unfold strength_scan_state_153 in PreH11; lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_14_split_goal_1 : extension_strength_safety_wit_14_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold strength_scan_state_153 in PreH13.
  lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_14_split_goal_2 : extension_strength_safety_wit_14_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold strength_scan_state_153 in PreH13.
  lia.
Qed.

Lemma proof_of_extension_strength_safety_wit_14 : extension_strength_safety_wit_14.
Proof.
  left.
  intros.
  entailer!.
  all: unfold strength_scan_state_153 in PreH13; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_1_split_goal_1 : extension_strength_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold strength_scan_state_153.
  entailer!.
  apply string_length_nonneg.
Qed.

Lemma proof_of_extension_strength_entail_wit_1_split_goal_2 : extension_strength_entail_wit_1_split_goal_2.
Proof.
  pre_process.
  entailer!.
  rewrite PreH1.
  apply string_length_nonneg.
Qed.

Lemma proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Proof.
  left.
  intros.
  entailer!.
  - unfold strength_scan_state_153.
    split.
    + split.
      * lia.
      * apply string_length_nonneg.
    + split.
      * simpl. lia.
      * lia.
  - rewrite PreH1.
    apply string_length_nonneg.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_1 : extension_strength_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  subst n.
  rewrite c_string_Znth_inside by lia.
  entailer!.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_2 : extension_strength_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  pose proof (c_string_char_bound str j PreH7 ltac:(subst n; lia)) as [_ Hj].
  entailer!.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_3 : extension_strength_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  pose proof (c_string_char_bound str j PreH7 ltac:(subst n; lia)) as [Hj _].
  entailer!.
Qed.

Lemma proof_of_extension_strength_entail_wit_2 : extension_strength_entail_wit_2.
Proof.
  left.
  intros.
  entailer!.
  - subst n.
    rewrite c_string_Znth_inside by lia.
    reflexivity.
  - pose proof (c_string_char_bound str j PreH6 ltac:(subst n; lia)) as [_ Hj].
    lia.
  - pose proof (c_string_char_bound str j PreH6 ltac:(subst n; lia)) as [Hj _].
    lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_1_split_goal_1 : extension_strength_entail_wit_3_1_split_goal_1.
Proof.
  pre_process.
  unfold strength_scan_state_153 in *.
  entailer!.
  subst n.
  destruct PreH12 as [[Hj0 Hjlen] [Hstrength [Hlb Hub]]].
  rewrite Hstrength.
  rewrite (sublist_split 0 (j + 1) j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite (@sublist_single Z 0 j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  match goal with
  | Hchr : chr = Znth j str 0 |- _ => rewrite <- Hchr
  end.
  assert (Hsnoc: forall l c, extension_strength_z (l +:: c) = extension_strength_z l + char_strength_delta_153 c).
  {
    induction l as [|a l IH]; intros c; simpl; [lia | rewrite IH; lia].
  }
  rewrite Hsnoc.
  unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  destruct (Z.leb_spec0 65 chr);
  destruct (Z.leb_spec0 chr 90);
  destruct (Z.leb_spec0 97 chr);
  destruct (Z.leb_spec0 chr 122); simpl; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_1 : extension_strength_entail_wit_3_1.
Proof.
  left.
  intros.
  entailer!.
  unfold strength_scan_state_153 in *.
  match goal with
  | Hstate :
      0 <= j <= string_length str /\
      strength = extension_strength_z (sublist 0 j str) /\
      - j <= strength <= j |- _ =>
      destruct Hstate as [[Hj0 Hjlen] [Hstrength [Hlb Hub]]]
  end.
  subst n.
  rewrite Hstrength.
  rewrite (sublist_split 0 (j + 1) j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite (@sublist_single Z 0 j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite <- PreH11.
  assert (Hsnoc: forall l c, extension_strength_z (l +:: c) = extension_strength_z l + char_strength_delta_153 c).
  {
    induction l as [|a l IH]; intros c; simpl; [lia | rewrite IH; lia].
  }
  rewrite Hsnoc.
  unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  destruct (Z.leb_spec0 65 chr);
  destruct (Z.leb_spec0 chr 90);
  destruct (Z.leb_spec0 97 chr);
  destruct (Z.leb_spec0 chr 122); simpl; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_2_split_goal_1 : extension_strength_entail_wit_3_2_split_goal_1.
Proof.
  pre_process.
  unfold strength_scan_state_153 in *.
  entailer!.
  subst n.
  destruct PreH13 as [[Hj0 Hjlen] [Hstrength [Hlb Hub]]].
  rewrite Hstrength.
  rewrite (sublist_split 0 (j + 1) j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite (@sublist_single Z 0 j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  match goal with
  | Hchr : chr = Znth j str 0 |- _ => rewrite <- Hchr
  end.
  assert (Hsnoc: forall l c, extension_strength_z (l +:: c) = extension_strength_z l + char_strength_delta_153 c).
  {
    induction l as [|a l IH]; intros c; simpl; [lia | rewrite IH; lia].
  }
  rewrite Hsnoc.
  unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  destruct (Z.leb_spec0 65 chr);
  destruct (Z.leb_spec0 chr 90);
  destruct (Z.leb_spec0 97 chr);
  destruct (Z.leb_spec0 chr 122); simpl; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_2 : extension_strength_entail_wit_3_2.
Proof.
  left.
  intros.
  entailer!.
  unfold strength_scan_state_153 in *.
  match goal with
  | Hstate :
      0 <= j <= string_length str /\
      strength = extension_strength_z (sublist 0 j str) /\
      - j <= strength <= j |- _ =>
      destruct Hstate as [[Hj0 Hjlen] [Hstrength [Hlb Hub]]]
  end.
  subst n.
  rewrite Hstrength.
  rewrite (sublist_split 0 (j + 1) j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite (@sublist_single Z 0 j str)
    by (unfold string_length in *; rewrite Zlength_correct in *; lia).
  rewrite <- PreH12.
  assert (Hsnoc: forall l c, extension_strength_z (l +:: c) = extension_strength_z l + char_strength_delta_153 c).
  {
    induction l as [|a l IH]; intros c; simpl; [lia | rewrite IH; lia].
  }
  rewrite Hsnoc.
  unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
  destruct (Z.leb_spec0 65 chr);
  destruct (Z.leb_spec0 chr 90);
  destruct (Z.leb_spec0 97 chr);
  destruct (Z.leb_spec0 chr 122); simpl; lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_3_split_goal_1 : extension_strength_entail_wit_3_3_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_3 : extension_strength_entail_wit_3_3.
Proof. Admitted. 

Lemma proof_of_extension_strength_entail_wit_3_4_split_goal_1 : extension_strength_entail_wit_3_4_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_4 : extension_strength_entail_wit_3_4.
Proof. Admitted. 

Lemma proof_of_extension_strength_entail_wit_3_5_split_goal_1 : extension_strength_entail_wit_3_5_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_5 : extension_strength_entail_wit_3_5.
Proof. Admitted. 

Lemma proof_of_extension_strength_return_wit_1_split_goal_1 : extension_strength_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_safety_wit_18_split_goal_1 : Strongest_Extension_safety_wit_18_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_18_split_goal_2 : Strongest_Extension_safety_wit_18_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_18 : Strongest_Extension_safety_wit_18.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_safety_wit_20_split_goal_1 : Strongest_Extension_safety_wit_20_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_20_split_goal_2 : Strongest_Extension_safety_wit_20_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_20 : Strongest_Extension_safety_wit_20.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_safety_wit_21_split_goal_1 : Strongest_Extension_safety_wit_21_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_21_split_goal_2 : Strongest_Extension_safety_wit_21_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_safety_wit_21 : Strongest_Extension_safety_wit_21.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_1 : Strongest_Extension_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_2 : Strongest_Extension_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_3 : Strongest_Extension_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_spatial : Strongest_Extension_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Proof. Admitted. 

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

Lemma proof_of_Strongest_Extension_entail_wit_5_split_goal_2 : Strongest_Extension_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5_split_goal_3 : Strongest_Extension_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5_split_goal_spatial : Strongest_Extension_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5 : Strongest_Extension_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_7_split_goal_spatial : Strongest_Extension_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_8_1_split_goal_1 : Strongest_Extension_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_8_1 : Strongest_Extension_entail_wit_8_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_8_2_split_goal_1 : Strongest_Extension_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_8_2 : Strongest_Extension_entail_wit_8_2.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_10_split_goal_1 : Strongest_Extension_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_10_split_goal_2 : Strongest_Extension_entail_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_10_split_goal_3 : Strongest_Extension_entail_wit_10_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_10_split_goal_4 : Strongest_Extension_entail_wit_10_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_10_split_goal_spatial : Strongest_Extension_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_10 : Strongest_Extension_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_1 : Strongest_Extension_entail_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_2 : Strongest_Extension_entail_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_3 : Strongest_Extension_entail_wit_13_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_4 : Strongest_Extension_entail_wit_13_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13_split_goal_spatial : Strongest_Extension_entail_wit_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_13 : Strongest_Extension_entail_wit_13.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_14_split_goal_1 : Strongest_Extension_entail_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_14_split_goal_spatial : Strongest_Extension_entail_wit_14_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_14 : Strongest_Extension_entail_wit_14.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_15_split_goal_1 : Strongest_Extension_entail_wit_15_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_15_split_goal_2 : Strongest_Extension_entail_wit_15_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_15_split_goal_3 : Strongest_Extension_entail_wit_15_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_15_split_goal_spatial : Strongest_Extension_entail_wit_15_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_15 : Strongest_Extension_entail_wit_15.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_16_split_goal_spatial : Strongest_Extension_entail_wit_16_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_16 : Strongest_Extension_entail_wit_16.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_17_split_goal_1 : Strongest_Extension_entail_wit_17_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_17_split_goal_spatial : Strongest_Extension_entail_wit_17_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_17 : Strongest_Extension_entail_wit_17.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_5_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_5_pure : Strongest_Extension_partial_solve_wit_5_pure.
Proof. Admitted. 
