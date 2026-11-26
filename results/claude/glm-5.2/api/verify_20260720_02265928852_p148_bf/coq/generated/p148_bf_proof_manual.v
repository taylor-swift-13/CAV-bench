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
From SimpleC.EE.CAV.verify_20260720_02265928852_p148_bf Require Import p148_bf_goal.
From SimpleC.EE.CAV.verify_20260720_02265928852_p148_bf Require Import p148_bf_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p148_bf.
Local Open Scope sac.

Lemma proof_of_bf_safety_wit_93_split_goal_1 : bf_safety_wit_93_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_safety_wit_93_split_goal_2 : bf_safety_wit_93_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_safety_wit_93 : bf_safety_wit_93.
Proof.
  aggressive_pre_process.
  unfold planet_min_index_148, planet_max_index_148 in *.
  destruct (Z.leb pos1 pos2) eqn:E.
  - apply Z.leb_le in E. split_pures; dump_pre_spatial; lia.
  - apply Z.leb_nle in E. split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_bf_entail_wit_1_split_goal_1 : bf_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1_split_goal_2 : bf_entail_wit_1_split_goal_2.
Proof. Abort.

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

Lemma proof_of_bf_entail_wit_1_split_goal_spatial : bf_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_1 : bf_entail_wit_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_2_split_goal_1 : bf_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_split_goal_2 : bf_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2_split_goal_spatial : bf_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_2 : bf_entail_wit_2.
Proof.
  aggressive_pre_process.
  assert (Hbound : forall (p : list Z), -1 <= planet_index_z_148 p <= 7).
  { intro p. unfold planet_index_z_148.
    destruct (get_planet_index (string_of_list_z_148 p)) as [n|] eqn:E.
    - simpl. split; [lia | ].
      unfold get_planet_index in E.
      assert (Hb : forall (sn : string) (l : list string) (i0 : nat),
        match snd (fold_left (fun acc q => let '(i,res) := acc in match res with Some _ => (S i, res) | None => if String.eqb q sn then (S i, Some i) else (S i, None) end) l (i0, None)) with
        | Some m => (m < i0 + length l)%nat
        | None => True
        end).
      { intros sn l. induction l; intros i0.
        - simpl. exact I.
        - simpl. destruct (String.eqb a sn) eqn:Eb.
          + assert (Hs : forall (l0 : list string) (k : nat),
              snd (fold_left (fun acc q => let '(i,res) := acc in match res with Some _ => (S i, res) | None => if String.eqb q sn then (S i, Some i) else (S i, None) end) l0 (k, Some i0)) = Some i0).
            { induction l0; intros k; simpl. - reflexivity. - apply IHl0. }
            rewrite Hs. simpl. lia.
          + specialize (IHl (S i0)). destruct (snd (fold_left (fun acc q => let '(i,res) := acc in match res with Some _ => (S i, res) | None => if String.eqb q sn then (S i, Some i) else (S i, None) end) l (S i0, None))) eqn:E2.
            * lia.
            * exact I. }
      pose proof (Hb (string_of_list_z_148 p) solar_system 0%nat) as H0.
      rewrite E in H0. simpl in H0. lia.
    - simpl. lia. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + unfold planet_scan_state_148. repeat split; try lia. pose proof (Hbound p2) as Hb. destruct (Z.eq_dec (planet_index_z_148 p2) (-1)) as [Heq|Hneq]; [ left | right ]; repeat split; try lia; try (left; repeat split; lia).
    + unfold planet_scan_state_148. repeat split; try lia. pose proof (Hbound p1) as Hb. destruct (Z.eq_dec (planet_index_z_148 p1) (-1)) as [Heq|Hneq]; [ left | right ]; repeat split; try lia; try (left; repeat split; lia).
Qed.

Lemma proof_of_bf_entail_wit_3_1_split_goal_1 : bf_entail_wit_3_1_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_1_split_goal_2 : bf_entail_wit_3_1_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_1_split_goal_spatial : bf_entail_wit_3_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_1 : bf_entail_wit_3_1.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_2_split_goal_1 : bf_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_2_split_goal_2 : bf_entail_wit_3_2_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_2_split_goal_spatial : bf_entail_wit_3_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_2 : bf_entail_wit_3_2.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_3_split_goal_1 : bf_entail_wit_3_3_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_3_split_goal_2 : bf_entail_wit_3_3_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_3_split_goal_spatial : bf_entail_wit_3_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_3 : bf_entail_wit_3_3.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_4_split_goal_1 : bf_entail_wit_3_4_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_4_split_goal_2 : bf_entail_wit_3_4_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_4_split_goal_spatial : bf_entail_wit_3_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_4 : bf_entail_wit_3_4.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_5_split_goal_1 : bf_entail_wit_3_5_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_5_split_goal_2 : bf_entail_wit_3_5_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_5_split_goal_spatial : bf_entail_wit_3_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_5 : bf_entail_wit_3_5.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_6_split_goal_1 : bf_entail_wit_3_6_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_6_split_goal_2 : bf_entail_wit_3_6_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_6_split_goal_spatial : bf_entail_wit_3_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_6 : bf_entail_wit_3_6.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_7_split_goal_1 : bf_entail_wit_3_7_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_7_split_goal_2 : bf_entail_wit_3_7_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_7_split_goal_spatial : bf_entail_wit_3_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_7 : bf_entail_wit_3_7.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_8_split_goal_1 : bf_entail_wit_3_8_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_8_split_goal_2 : bf_entail_wit_3_8_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_8_split_goal_spatial : bf_entail_wit_3_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_8 : bf_entail_wit_3_8.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_9_split_goal_1 : bf_entail_wit_3_9_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_9_split_goal_2 : bf_entail_wit_3_9_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_9_split_goal_spatial : bf_entail_wit_3_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_9 : bf_entail_wit_3_9.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_10_split_goal_1 : bf_entail_wit_3_10_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_10_split_goal_2 : bf_entail_wit_3_10_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_10_split_goal_spatial : bf_entail_wit_3_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_10 : bf_entail_wit_3_10.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_11_split_goal_1 : bf_entail_wit_3_11_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_11_split_goal_2 : bf_entail_wit_3_11_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_11_split_goal_spatial : bf_entail_wit_3_11_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_11 : bf_entail_wit_3_11.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_12_split_goal_1 : bf_entail_wit_3_12_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_12_split_goal_2 : bf_entail_wit_3_12_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_12_split_goal_spatial : bf_entail_wit_3_12_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_12 : bf_entail_wit_3_12.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_13_split_goal_1 : bf_entail_wit_3_13_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_13_split_goal_2 : bf_entail_wit_3_13_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_13_split_goal_spatial : bf_entail_wit_3_13_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_13 : bf_entail_wit_3_13.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_14_split_goal_1 : bf_entail_wit_3_14_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_14_split_goal_2 : bf_entail_wit_3_14_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_14_split_goal_spatial : bf_entail_wit_3_14_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_14 : bf_entail_wit_3_14.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_15_split_goal_1 : bf_entail_wit_3_15_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_15_split_goal_2 : bf_entail_wit_3_15_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_15_split_goal_spatial : bf_entail_wit_3_15_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_15 : bf_entail_wit_3_15.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_16_split_goal_1 : bf_entail_wit_3_16_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_16_split_goal_2 : bf_entail_wit_3_16_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_16_split_goal_spatial : bf_entail_wit_3_16_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_16 : bf_entail_wit_3_16.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_17_split_goal_1 : bf_entail_wit_3_17_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_17_split_goal_2 : bf_entail_wit_3_17_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_17_split_goal_spatial : bf_entail_wit_3_17_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_17 : bf_entail_wit_3_17.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_18_split_goal_1 : bf_entail_wit_3_18_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_18_split_goal_2 : bf_entail_wit_3_18_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_18_split_goal_spatial : bf_entail_wit_3_18_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_18 : bf_entail_wit_3_18.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_19_split_goal_1 : bf_entail_wit_3_19_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_19_split_goal_2 : bf_entail_wit_3_19_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_19_split_goal_spatial : bf_entail_wit_3_19_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_19 : bf_entail_wit_3_19.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_20_split_goal_1 : bf_entail_wit_3_20_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_20_split_goal_2 : bf_entail_wit_3_20_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_20_split_goal_spatial : bf_entail_wit_3_20_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_20 : bf_entail_wit_3_20.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_21_split_goal_1 : bf_entail_wit_3_21_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_21_split_goal_2 : bf_entail_wit_3_21_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_21_split_goal_spatial : bf_entail_wit_3_21_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_21 : bf_entail_wit_3_21.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_22_split_goal_1 : bf_entail_wit_3_22_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_22_split_goal_2 : bf_entail_wit_3_22_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_22_split_goal_spatial : bf_entail_wit_3_22_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_22 : bf_entail_wit_3_22.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_23_split_goal_1 : bf_entail_wit_3_23_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_23_split_goal_2 : bf_entail_wit_3_23_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_23_split_goal_spatial : bf_entail_wit_3_23_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_23 : bf_entail_wit_3_23.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_24_split_goal_1 : bf_entail_wit_3_24_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_24_split_goal_2 : bf_entail_wit_3_24_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_24_split_goal_spatial : bf_entail_wit_3_24_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_24 : bf_entail_wit_3_24.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_25_split_goal_1 : bf_entail_wit_3_25_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_25_split_goal_2 : bf_entail_wit_3_25_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_25_split_goal_spatial : bf_entail_wit_3_25_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_25 : bf_entail_wit_3_25.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_26_split_goal_1 : bf_entail_wit_3_26_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_26_split_goal_2 : bf_entail_wit_3_26_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_26_split_goal_spatial : bf_entail_wit_3_26_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_26 : bf_entail_wit_3_26.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_27_split_goal_1 : bf_entail_wit_3_27_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_27_split_goal_2 : bf_entail_wit_3_27_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_27_split_goal_spatial : bf_entail_wit_3_27_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_27 : bf_entail_wit_3_27.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_28_split_goal_1 : bf_entail_wit_3_28_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_28_split_goal_2 : bf_entail_wit_3_28_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_28_split_goal_spatial : bf_entail_wit_3_28_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_28 : bf_entail_wit_3_28.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_29_split_goal_1 : bf_entail_wit_3_29_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_29_split_goal_2 : bf_entail_wit_3_29_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_29_split_goal_spatial : bf_entail_wit_3_29_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_29 : bf_entail_wit_3_29.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_30_split_goal_1 : bf_entail_wit_3_30_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_30_split_goal_2 : bf_entail_wit_3_30_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_30_split_goal_spatial : bf_entail_wit_3_30_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_30 : bf_entail_wit_3_30.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_31_split_goal_1 : bf_entail_wit_3_31_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_31_split_goal_2 : bf_entail_wit_3_31_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_31_split_goal_spatial : bf_entail_wit_3_31_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_31 : bf_entail_wit_3_31.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_3_32_split_goal_1 : bf_entail_wit_3_32_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_32_split_goal_2 : bf_entail_wit_3_32_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_32_split_goal_spatial : bf_entail_wit_3_32_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_3_32 : bf_entail_wit_3_32.
Proof. Admitted. 

Lemma proof_of_bf_entail_wit_4_split_goal_1 : bf_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_entail_wit_4_split_goal_2 : bf_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_entail_wit_4_split_goal_spatial : bf_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_entail_wit_4 : bf_entail_wit_4.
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
Proof.
  aggressive_pre_process.
  Exists rows_2.
  assert (Hhi : hi <= 7) by (rewrite PreH10; unfold planet_max_index_148; destruct (Z.leb pos1 pos2); lia).
  assert (Hlo : 0 <= lo) by (rewrite PreH9; unfold planet_min_index_148; destruct (Z.leb pos1 pos2); lia).
  assert (Hm : m = 1) by lia. subst m.
  split_pure_spatial. + cancel. + split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_bf_entail_wit_8 : bf_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_1_split_goal_1 : bf_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_2 : bf_return_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_3 : bf_return_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_4 : bf_return_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_5 : bf_return_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_6 : bf_return_wit_1_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_7 : bf_return_wit_1_split_goal_7.
Proof. Abort.

Lemma proof_of_bf_return_wit_1_split_goal_spatial : bf_return_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_1 : bf_return_wit_1.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_2_split_goal_1 : bf_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_2 : bf_return_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_3 : bf_return_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_4 : bf_return_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_5 : bf_return_wit_2_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_6 : bf_return_wit_2_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_7 : bf_return_wit_2_split_goal_7.
Proof. Abort.

Lemma proof_of_bf_return_wit_2_split_goal_spatial : bf_return_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_2 : bf_return_wit_2.
Proof. Admitted. 

Lemma proof_of_bf_return_wit_3_split_goal_1 : bf_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_2 : bf_return_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_3 : bf_return_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_4 : bf_return_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_5 : bf_return_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_6 : bf_return_wit_3_split_goal_6.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_7 : bf_return_wit_3_split_goal_7.
Proof. Abort.

Lemma proof_of_bf_return_wit_3_split_goal_spatial : bf_return_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_bf_return_wit_3 : bf_return_wit_3.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_1 : bf_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_2 : bf_partial_solve_wit_3_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_3 : bf_partial_solve_wit_3_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure_split_goal_4 : bf_partial_solve_wit_3_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_3_pure : bf_partial_solve_wit_3_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_1 : bf_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_2 : bf_partial_solve_wit_4_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_3 : bf_partial_solve_wit_4_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure_split_goal_4 : bf_partial_solve_wit_4_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_4_pure : bf_partial_solve_wit_4_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_1 : bf_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_2 : bf_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_3 : bf_partial_solve_wit_5_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure_split_goal_4 : bf_partial_solve_wit_5_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_5_pure : bf_partial_solve_wit_5_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_1 : bf_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_2 : bf_partial_solve_wit_6_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_3 : bf_partial_solve_wit_6_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure_split_goal_4 : bf_partial_solve_wit_6_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_6_pure : bf_partial_solve_wit_6_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_1 : bf_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_2 : bf_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_3 : bf_partial_solve_wit_7_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure_split_goal_4 : bf_partial_solve_wit_7_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_7_pure : bf_partial_solve_wit_7_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_1 : bf_partial_solve_wit_8_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_2 : bf_partial_solve_wit_8_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_3 : bf_partial_solve_wit_8_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure_split_goal_4 : bf_partial_solve_wit_8_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_8_pure : bf_partial_solve_wit_8_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_1 : bf_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_2 : bf_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_3 : bf_partial_solve_wit_9_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure_split_goal_4 : bf_partial_solve_wit_9_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_9_pure : bf_partial_solve_wit_9_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_1 : bf_partial_solve_wit_10_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_2 : bf_partial_solve_wit_10_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_3 : bf_partial_solve_wit_10_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure_split_goal_4 : bf_partial_solve_wit_10_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_10_pure : bf_partial_solve_wit_10_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_1 : bf_partial_solve_wit_11_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_2 : bf_partial_solve_wit_11_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_3 : bf_partial_solve_wit_11_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure_split_goal_4 : bf_partial_solve_wit_11_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_11_pure : bf_partial_solve_wit_11_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_1 : bf_partial_solve_wit_12_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_2 : bf_partial_solve_wit_12_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_3 : bf_partial_solve_wit_12_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure_split_goal_4 : bf_partial_solve_wit_12_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_12_pure : bf_partial_solve_wit_12_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_1 : bf_partial_solve_wit_13_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_2 : bf_partial_solve_wit_13_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_3 : bf_partial_solve_wit_13_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure_split_goal_4 : bf_partial_solve_wit_13_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_13_pure : bf_partial_solve_wit_13_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_1 : bf_partial_solve_wit_14_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_2 : bf_partial_solve_wit_14_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_3 : bf_partial_solve_wit_14_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure_split_goal_4 : bf_partial_solve_wit_14_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_14_pure : bf_partial_solve_wit_14_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_1 : bf_partial_solve_wit_15_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_2 : bf_partial_solve_wit_15_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_3 : bf_partial_solve_wit_15_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure_split_goal_4 : bf_partial_solve_wit_15_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_15_pure : bf_partial_solve_wit_15_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_1 : bf_partial_solve_wit_16_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_2 : bf_partial_solve_wit_16_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_3 : bf_partial_solve_wit_16_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure_split_goal_4 : bf_partial_solve_wit_16_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_16_pure : bf_partial_solve_wit_16_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_1 : bf_partial_solve_wit_17_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_2 : bf_partial_solve_wit_17_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_3 : bf_partial_solve_wit_17_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure_split_goal_4 : bf_partial_solve_wit_17_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_17_pure : bf_partial_solve_wit_17_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_1 : bf_partial_solve_wit_18_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_2 : bf_partial_solve_wit_18_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_3 : bf_partial_solve_wit_18_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure_split_goal_4 : bf_partial_solve_wit_18_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_18_pure : bf_partial_solve_wit_18_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_1 : bf_partial_solve_wit_19_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_2 : bf_partial_solve_wit_19_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_3 : bf_partial_solve_wit_19_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure_split_goal_4 : bf_partial_solve_wit_19_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_19_pure : bf_partial_solve_wit_19_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_1 : bf_partial_solve_wit_20_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_2 : bf_partial_solve_wit_20_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_3 : bf_partial_solve_wit_20_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure_split_goal_4 : bf_partial_solve_wit_20_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_20_pure : bf_partial_solve_wit_20_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_1 : bf_partial_solve_wit_21_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_2 : bf_partial_solve_wit_21_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_3 : bf_partial_solve_wit_21_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure_split_goal_4 : bf_partial_solve_wit_21_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_21_pure : bf_partial_solve_wit_21_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_1 : bf_partial_solve_wit_22_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_2 : bf_partial_solve_wit_22_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_3 : bf_partial_solve_wit_22_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure_split_goal_4 : bf_partial_solve_wit_22_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_22_pure : bf_partial_solve_wit_22_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_1 : bf_partial_solve_wit_23_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_2 : bf_partial_solve_wit_23_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_3 : bf_partial_solve_wit_23_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure_split_goal_4 : bf_partial_solve_wit_23_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_23_pure : bf_partial_solve_wit_23_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_1 : bf_partial_solve_wit_24_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_2 : bf_partial_solve_wit_24_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_3 : bf_partial_solve_wit_24_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure_split_goal_4 : bf_partial_solve_wit_24_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_24_pure : bf_partial_solve_wit_24_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_1 : bf_partial_solve_wit_25_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_2 : bf_partial_solve_wit_25_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_3 : bf_partial_solve_wit_25_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure_split_goal_4 : bf_partial_solve_wit_25_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_25_pure : bf_partial_solve_wit_25_pure.
Proof. Admitted. 

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_1 : bf_partial_solve_wit_26_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_2 : bf_partial_solve_wit_26_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_3 : bf_partial_solve_wit_26_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure_split_goal_4 : bf_partial_solve_wit_26_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_bf_partial_solve_wit_26_pure : bf_partial_solve_wit_26_pure.
Proof. Admitted. 

