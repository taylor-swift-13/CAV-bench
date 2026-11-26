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
From SimpleC.EE.CAV.verify_20260713_02172222304_p148_bf Require Import p148_bf_goal.
From SimpleC.EE.CAV.verify_20260713_02172222304_p148_bf Require Import p148_bf_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p148_bf.
Local Open Scope sac.
Import ListNotations.

Local Ltac normalize_lit s :=
  replace (LitMap s + 0 * sizeof (CHAR)) with (LitMap s) by
    (rewrite Z.mul_0_l; rewrite Z.add_0_r; reflexivity);
  replace
    (Zlength (StringToList_nat s (Z.to_nat (Z.of_nat (String.length s)))) + 1)
    with (Z.of_nat (String.length s) + 1)
    by (vm_compute; reflexivity);
  replace
    (StringToList_nat s (Z.to_nat (Z.of_nat (String.length s))) +:: 0)
    with (StringToList_nat s (Z.to_nat (Z.of_nat (String.length s) + 1)))
    by (vm_compute; reflexivity).

Local Ltac solve_return_len :=
  rewrite !Zlength_nil;
  entailer!;
  lia.

Lemma proof_of_bf_entail_wit_1_split_goal_1 : bf_entail_wit_1_split_goal_1.
Proof.
  unfold bf_entail_wit_1_split_goal_1.
  intros.
  entailer!.
  set (s := string_of_list_z_148 p2).
  unfold planet_scan_state_148, planet_index_z_148, get_planet_index, solar_system.
  change (string_of_list_z_148 p2) with s.
  cbn.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?; cbn
  end.
  all: lia.
Qed.

Lemma proof_of_bf_entail_wit_1_split_goal_2 : bf_entail_wit_1_split_goal_2.
Proof.
  unfold bf_entail_wit_1_split_goal_2.
  intros.
  entailer!.
  set (s := string_of_list_z_148 p1).
  unfold planet_scan_state_148, planet_index_z_148, get_planet_index, solar_system.
  change (string_of_list_z_148 p1) with s.
  cbn.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b eqn:?; cbn
  end.
  all: lia.
Qed.

Lemma proof_of_bf_entail_wit_1_split_goal_3 : bf_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_4 : bf_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_5 : bf_entail_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_6 : bf_entail_wit_1_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_7 : bf_entail_wit_1_split_goal_7.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_8 : bf_entail_wit_1_split_goal_8.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_9 : bf_entail_wit_1_split_goal_9.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_10 : bf_entail_wit_1_split_goal_10.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_11 : bf_entail_wit_1_split_goal_11.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_spatial : bf_entail_wit_1_split_goal_spatial.
Proof.
  pre_process.
  sep_apply_l_atomic (GlobalStrings_split LitMap ("Neptune"%string)).
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap ["Neptune"%string] ("Uranus"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Uranus"%string; "Neptune"%string] ("Saturn"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Saturn"%string; "Uranus"%string; "Neptune"%string]
       ("Jupiter"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Jupiter"%string; "Saturn"%string; "Uranus"%string; "Neptune"%string]
       ("Mars"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Mars"%string; "Jupiter"%string; "Saturn"%string;
        "Uranus"%string; "Neptune"%string]
       ("Earth"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Earth"%string; "Mars"%string; "Jupiter"%string; "Saturn"%string;
        "Uranus"%string; "Neptune"%string]
       ("Venus"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  sep_apply_l_atomic
    (GlobalStrings_missing_split LitMap
       ["Venus"%string; "Earth"%string; "Mars"%string; "Jupiter"%string;
        "Saturn"%string; "Uranus"%string; "Neptune"%string]
       ("Mercury"%string)).
  { entailer!.
    simpl.
    intro H.
    repeat match type of H with
           | _ \/ _ => destruct H as [H | H]
           end.
    all: try contradiction.
    all: discriminate. }
  unfold store_stringLit.
  entailer!.
  unfold all_planet_literals_148.
  unfold planet_payload_148, planet_literal_148, lit_payload_148.
  unfold mercury_literal_148, venus_literal_148, earth_literal_148, mars_literal_148.
  unfold jupiter_literal_148, saturn_literal_148, uranus_literal_148, neptune_literal_148.
  unfold string_length, c_string.
  cbv [StringLength StringToList].
  normalize_lit "Neptune"%string.
  normalize_lit "Uranus"%string.
  normalize_lit "Saturn"%string.
  normalize_lit "Jupiter"%string.
  normalize_lit "Mars"%string.
  normalize_lit "Earth"%string.
  normalize_lit "Venus"%string.
  normalize_lit "Mercury"%string.
  cancel.
Qed.

Lemma proof_of_bf_entail_wit_1 : bf_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_1_split_goal_1 : bf_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_1_split_goal_2 : bf_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_1_split_goal_spatial : bf_entail_wit_2_1_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_bf_entail_wit_2_1 : bf_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_2_split_goal_1 : bf_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_2_split_goal_2 : bf_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_2_split_goal_spatial : bf_entail_wit_2_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_2 : bf_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_3_split_goal_1 : bf_entail_wit_2_3_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_3_split_goal_2 : bf_entail_wit_2_3_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_3_split_goal_3 : bf_entail_wit_2_3_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_3_split_goal_4 : bf_entail_wit_2_3_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_3_split_goal_spatial : bf_entail_wit_2_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_3 : bf_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_4_split_goal_1 : bf_entail_wit_2_4_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_4_split_goal_2 : bf_entail_wit_2_4_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_4_split_goal_3 : bf_entail_wit_2_4_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_4_split_goal_4 : bf_entail_wit_2_4_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_4_split_goal_spatial : bf_entail_wit_2_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_4 : bf_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_5_split_goal_1 : bf_entail_wit_2_5_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_5_split_goal_2 : bf_entail_wit_2_5_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_5_split_goal_spatial : bf_entail_wit_2_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_5 : bf_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_6_split_goal_1 : bf_entail_wit_2_6_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_6_split_goal_2 : bf_entail_wit_2_6_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_6_split_goal_spatial : bf_entail_wit_2_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_6 : bf_entail_wit_2_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_7_split_goal_1 : bf_entail_wit_2_7_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_7_split_goal_2 : bf_entail_wit_2_7_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_7_split_goal_3 : bf_entail_wit_2_7_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_7_split_goal_4 : bf_entail_wit_2_7_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_7_split_goal_spatial : bf_entail_wit_2_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_7 : bf_entail_wit_2_7.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_8_split_goal_1 : bf_entail_wit_2_8_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_8_split_goal_2 : bf_entail_wit_2_8_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_8_split_goal_3 : bf_entail_wit_2_8_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_8_split_goal_4 : bf_entail_wit_2_8_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_8_split_goal_spatial : bf_entail_wit_2_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_8 : bf_entail_wit_2_8.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_9_split_goal_1 : bf_entail_wit_2_9_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_9_split_goal_2 : bf_entail_wit_2_9_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_9_split_goal_spatial : bf_entail_wit_2_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_9 : bf_entail_wit_2_9.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_10_split_goal_1 : bf_entail_wit_2_10_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_10_split_goal_2 : bf_entail_wit_2_10_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_10_split_goal_spatial : bf_entail_wit_2_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_10 : bf_entail_wit_2_10.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_11_split_goal_1 : bf_entail_wit_2_11_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_11_split_goal_2 : bf_entail_wit_2_11_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_11_split_goal_3 : bf_entail_wit_2_11_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_11_split_goal_4 : bf_entail_wit_2_11_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_11_split_goal_spatial : bf_entail_wit_2_11_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_11 : bf_entail_wit_2_11.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_12_split_goal_1 : bf_entail_wit_2_12_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_12_split_goal_2 : bf_entail_wit_2_12_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_12_split_goal_3 : bf_entail_wit_2_12_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_12_split_goal_4 : bf_entail_wit_2_12_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_12_split_goal_spatial : bf_entail_wit_2_12_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_12 : bf_entail_wit_2_12.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_13_split_goal_1 : bf_entail_wit_2_13_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_13_split_goal_2 : bf_entail_wit_2_13_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_13_split_goal_spatial : bf_entail_wit_2_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_13 : bf_entail_wit_2_13.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_14_split_goal_1 : bf_entail_wit_2_14_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_14_split_goal_2 : bf_entail_wit_2_14_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_14_split_goal_spatial : bf_entail_wit_2_14_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_14 : bf_entail_wit_2_14.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_15_split_goal_1 : bf_entail_wit_2_15_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_15_split_goal_2 : bf_entail_wit_2_15_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_15_split_goal_3 : bf_entail_wit_2_15_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_15_split_goal_4 : bf_entail_wit_2_15_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_15_split_goal_spatial : bf_entail_wit_2_15_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_15 : bf_entail_wit_2_15.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_16_split_goal_1 : bf_entail_wit_2_16_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_16_split_goal_2 : bf_entail_wit_2_16_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_16_split_goal_3 : bf_entail_wit_2_16_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_16_split_goal_4 : bf_entail_wit_2_16_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_16_split_goal_spatial : bf_entail_wit_2_16_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_16 : bf_entail_wit_2_16.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_17_split_goal_1 : bf_entail_wit_2_17_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_17_split_goal_2 : bf_entail_wit_2_17_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_17_split_goal_spatial : bf_entail_wit_2_17_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_17 : bf_entail_wit_2_17.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_18_split_goal_1 : bf_entail_wit_2_18_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_18_split_goal_2 : bf_entail_wit_2_18_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_18_split_goal_spatial : bf_entail_wit_2_18_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_18 : bf_entail_wit_2_18.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_19_split_goal_1 : bf_entail_wit_2_19_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_19_split_goal_2 : bf_entail_wit_2_19_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_19_split_goal_3 : bf_entail_wit_2_19_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_19_split_goal_4 : bf_entail_wit_2_19_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_19_split_goal_spatial : bf_entail_wit_2_19_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_19 : bf_entail_wit_2_19.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_20_split_goal_1 : bf_entail_wit_2_20_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_20_split_goal_2 : bf_entail_wit_2_20_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_20_split_goal_3 : bf_entail_wit_2_20_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_20_split_goal_4 : bf_entail_wit_2_20_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_20_split_goal_spatial : bf_entail_wit_2_20_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_20 : bf_entail_wit_2_20.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_21_split_goal_1 : bf_entail_wit_2_21_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_21_split_goal_2 : bf_entail_wit_2_21_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_21_split_goal_spatial : bf_entail_wit_2_21_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_21 : bf_entail_wit_2_21.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_22_split_goal_1 : bf_entail_wit_2_22_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_22_split_goal_2 : bf_entail_wit_2_22_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_22_split_goal_spatial : bf_entail_wit_2_22_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_22 : bf_entail_wit_2_22.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_23_split_goal_1 : bf_entail_wit_2_23_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_23_split_goal_2 : bf_entail_wit_2_23_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_23_split_goal_3 : bf_entail_wit_2_23_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_23_split_goal_4 : bf_entail_wit_2_23_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_23_split_goal_spatial : bf_entail_wit_2_23_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_23 : bf_entail_wit_2_23.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_24_split_goal_1 : bf_entail_wit_2_24_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_24_split_goal_2 : bf_entail_wit_2_24_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_24_split_goal_3 : bf_entail_wit_2_24_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_24_split_goal_4 : bf_entail_wit_2_24_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_24_split_goal_spatial : bf_entail_wit_2_24_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_24 : bf_entail_wit_2_24.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_25_split_goal_1 : bf_entail_wit_2_25_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_25_split_goal_2 : bf_entail_wit_2_25_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_25_split_goal_spatial : bf_entail_wit_2_25_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_25 : bf_entail_wit_2_25.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_26_split_goal_1 : bf_entail_wit_2_26_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_26_split_goal_2 : bf_entail_wit_2_26_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_26_split_goal_spatial : bf_entail_wit_2_26_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_26 : bf_entail_wit_2_26.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_27_split_goal_1 : bf_entail_wit_2_27_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_27_split_goal_2 : bf_entail_wit_2_27_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_27_split_goal_3 : bf_entail_wit_2_27_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_27_split_goal_4 : bf_entail_wit_2_27_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_27_split_goal_spatial : bf_entail_wit_2_27_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_27 : bf_entail_wit_2_27.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_28_split_goal_1 : bf_entail_wit_2_28_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_28_split_goal_2 : bf_entail_wit_2_28_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_28_split_goal_3 : bf_entail_wit_2_28_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_28_split_goal_4 : bf_entail_wit_2_28_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_28_split_goal_spatial : bf_entail_wit_2_28_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_28 : bf_entail_wit_2_28.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_29_split_goal_1 : bf_entail_wit_2_29_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_29_split_goal_2 : bf_entail_wit_2_29_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_29_split_goal_spatial : bf_entail_wit_2_29_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_29 : bf_entail_wit_2_29.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_30_split_goal_1 : bf_entail_wit_2_30_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_30_split_goal_2 : bf_entail_wit_2_30_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_30_split_goal_spatial : bf_entail_wit_2_30_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_30 : bf_entail_wit_2_30.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_31_split_goal_1 : bf_entail_wit_2_31_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_31_split_goal_2 : bf_entail_wit_2_31_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_31_split_goal_3 : bf_entail_wit_2_31_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_31_split_goal_4 : bf_entail_wit_2_31_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_31_split_goal_spatial : bf_entail_wit_2_31_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_31 : bf_entail_wit_2_31.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_32_split_goal_1 : bf_entail_wit_2_32_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_32_split_goal_2 : bf_entail_wit_2_32_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_32_split_goal_3 : bf_entail_wit_2_32_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_32_split_goal_4 : bf_entail_wit_2_32_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_32_split_goal_spatial : bf_entail_wit_2_32_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_32 : bf_entail_wit_2_32.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_split_goal_1 : bf_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_split_goal_2 : bf_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_split_goal_spatial : bf_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3 : bf_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_4_1 : bf_entail_wit_4_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_4_2 : bf_entail_wit_4_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_5_1_split_goal_1 : bf_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_2 : bf_entail_wit_5_1_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_3 : bf_entail_wit_5_1_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_4 : bf_entail_wit_5_1_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_5 : bf_entail_wit_5_1_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_6 : bf_entail_wit_5_1_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1_split_goal_spatial : bf_entail_wit_5_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_1 : bf_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_5_2_split_goal_1 : bf_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_2 : bf_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_3 : bf_entail_wit_5_2_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_4 : bf_entail_wit_5_2_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_5 : bf_entail_wit_5_2_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_6 : bf_entail_wit_5_2_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2_split_goal_spatial : bf_entail_wit_5_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_5_2 : bf_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_6 : bf_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_1 : bf_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_2 : bf_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_3 : bf_entail_wit_7_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_4 : bf_entail_wit_7_4.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_5 : bf_entail_wit_7_5.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_6 : bf_entail_wit_7_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_7 : bf_entail_wit_7_7.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_8 : bf_entail_wit_7_8.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_9 : bf_entail_wit_7_9.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_10 : bf_entail_wit_7_10.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_11 : bf_entail_wit_7_11.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_12 : bf_entail_wit_7_12.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_13 : bf_entail_wit_7_13.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_14 : bf_entail_wit_7_14.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_15 : bf_entail_wit_7_15.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_16 : bf_entail_wit_7_16.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_17 : bf_entail_wit_7_17.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_18 : bf_entail_wit_7_18.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_19 : bf_entail_wit_7_19.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_20 : bf_entail_wit_7_20.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_21 : bf_entail_wit_7_21.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_22 : bf_entail_wit_7_22.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_23 : bf_entail_wit_7_23.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_24 : bf_entail_wit_7_24.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_25 : bf_entail_wit_7_25.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_26 : bf_entail_wit_7_26.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_27 : bf_entail_wit_7_27.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_28 : bf_entail_wit_7_28.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_29 : bf_entail_wit_7_29.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_30 : bf_entail_wit_7_30.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_31 : bf_entail_wit_7_31.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_32 : bf_entail_wit_7_32.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_33 : bf_entail_wit_7_33.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_34 : bf_entail_wit_7_34.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_35 : bf_entail_wit_7_35.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_36 : bf_entail_wit_7_36.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_37 : bf_entail_wit_7_37.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_38 : bf_entail_wit_7_38.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_39 : bf_entail_wit_7_39.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_40 : bf_entail_wit_7_40.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_41 : bf_entail_wit_7_41.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_7_42 : bf_entail_wit_7_42.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_8 : bf_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_1 : bf_entail_wit_9_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_2 : bf_entail_wit_9_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_3 : bf_entail_wit_9_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_4 : bf_entail_wit_9_4.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_5 : bf_entail_wit_9_5.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_6 : bf_entail_wit_9_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_9_7 : bf_entail_wit_9_7.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_1 : bf_entail_wit_10_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_2 : bf_entail_wit_10_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_3 : bf_entail_wit_10_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_4 : bf_entail_wit_10_4.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_5 : bf_entail_wit_10_5.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_6 : bf_entail_wit_10_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_10_7 : bf_entail_wit_10_7.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_1_split_goal_spatial : bf_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_1 : bf_return_wit_1.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_2_split_goal_spatial : bf_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_2 : bf_return_wit_2.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_3_split_goal_spatial : bf_return_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_3 : bf_return_wit_3.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_4_split_goal_spatial : bf_return_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_4 : bf_return_wit_4.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_5_split_goal_spatial : bf_return_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_5 : bf_return_wit_5.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_6_split_goal_spatial : bf_return_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_6 : bf_return_wit_6.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_7_split_goal_spatial : bf_return_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_7 : bf_return_wit_7.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_8_split_goal_1 : bf_return_wit_8_split_goal_1.
Proof.
  unfold bf_return_wit_8_split_goal_1; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_2 : bf_return_wit_8_split_goal_2.
Proof.
  unfold bf_return_wit_8_split_goal_2; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_3 : bf_return_wit_8_split_goal_3.
Proof.
  unfold bf_return_wit_8_split_goal_3; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_4 : bf_return_wit_8_split_goal_4.
Proof.
  unfold bf_return_wit_8_split_goal_4; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_5 : bf_return_wit_8_split_goal_5.
Proof.
  unfold bf_return_wit_8_split_goal_5; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_6 : bf_return_wit_8_split_goal_6.
Proof.
  unfold bf_return_wit_8_split_goal_6; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_8_split_goal_spatial : bf_return_wit_8_split_goal_spatial.
Proof.
  unfold bf_return_wit_8_split_goal_spatial; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  rewrite !Zlength_nil.
  entailer!.
Qed.

Lemma proof_of_bf_return_wit_8 : bf_return_wit_8.
Proof.
  unfold bf_return_wit_8.
  right; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  rewrite !Zlength_nil.
  entailer!.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_1 : bf_return_wit_9_split_goal_1.
Proof.
  unfold bf_return_wit_9_split_goal_1; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_2 : bf_return_wit_9_split_goal_2.
Proof.
  unfold bf_return_wit_9_split_goal_2; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_3 : bf_return_wit_9_split_goal_3.
Proof.
  unfold bf_return_wit_9_split_goal_3; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_4 : bf_return_wit_9_split_goal_4.
Proof.
  unfold bf_return_wit_9_split_goal_4; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_5 : bf_return_wit_9_split_goal_5.
Proof.
  unfold bf_return_wit_9_split_goal_5; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_6 : bf_return_wit_9_split_goal_6.
Proof.
  unfold bf_return_wit_9_split_goal_6; intros.
  rewrite <- PreH32.
  rewrite PreH25.
  solve_return_len.
Qed.

Lemma proof_of_bf_return_wit_9_split_goal_spatial : bf_return_wit_9_split_goal_spatial.
Proof.
  unfold bf_return_wit_9_split_goal_spatial; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  rewrite !Zlength_nil.
  entailer!.
Qed.

Lemma proof_of_bf_return_wit_9 : bf_return_wit_9.
Proof.
  unfold bf_return_wit_9.
  right; intros.
  rewrite <- PreH33.
  rewrite <- PreH32.
  rewrite PreH26.
  rewrite PreH25.
  rewrite !Zlength_nil.
  entailer!.
Qed.

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_1 : bf_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_2 : bf_partial_solve_wit_3_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure : bf_partial_solve_wit_3_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_1 : bf_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_2 : bf_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure : bf_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_1 : bf_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_2 : bf_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure : bf_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_1 : bf_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_2 : bf_partial_solve_wit_6_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure : bf_partial_solve_wit_6_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_1 : bf_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_2 : bf_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure : bf_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_1 : bf_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_2 : bf_partial_solve_wit_8_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure : bf_partial_solve_wit_8_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_1 : bf_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_2 : bf_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure : bf_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_1 : bf_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_2 : bf_partial_solve_wit_10_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure : bf_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_1 : bf_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_2 : bf_partial_solve_wit_11_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure : bf_partial_solve_wit_11_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_1 : bf_partial_solve_wit_12_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_2 : bf_partial_solve_wit_12_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure : bf_partial_solve_wit_12_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_1 : bf_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_2 : bf_partial_solve_wit_13_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure : bf_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_1 : bf_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_2 : bf_partial_solve_wit_14_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure : bf_partial_solve_wit_14_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_1 : bf_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_2 : bf_partial_solve_wit_15_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure : bf_partial_solve_wit_15_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_1 : bf_partial_solve_wit_16_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_2 : bf_partial_solve_wit_16_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure : bf_partial_solve_wit_16_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_1 : bf_partial_solve_wit_17_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_2 : bf_partial_solve_wit_17_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure : bf_partial_solve_wit_17_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_1 : bf_partial_solve_wit_18_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_2 : bf_partial_solve_wit_18_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure : bf_partial_solve_wit_18_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_1 : bf_partial_solve_wit_19_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_2 : bf_partial_solve_wit_19_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure : bf_partial_solve_wit_19_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_1 : bf_partial_solve_wit_20_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_2 : bf_partial_solve_wit_20_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure : bf_partial_solve_wit_20_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_1 : bf_partial_solve_wit_21_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_2 : bf_partial_solve_wit_21_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure : bf_partial_solve_wit_21_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_1 : bf_partial_solve_wit_22_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_2 : bf_partial_solve_wit_22_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure : bf_partial_solve_wit_22_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_1 : bf_partial_solve_wit_23_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_2 : bf_partial_solve_wit_23_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure : bf_partial_solve_wit_23_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_1 : bf_partial_solve_wit_24_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_2 : bf_partial_solve_wit_24_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure : bf_partial_solve_wit_24_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_1 : bf_partial_solve_wit_25_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_2 : bf_partial_solve_wit_25_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure : bf_partial_solve_wit_25_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_1 : bf_partial_solve_wit_26_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_2 : bf_partial_solve_wit_26_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure : bf_partial_solve_wit_26_pure.
Proof. Admitted. 
