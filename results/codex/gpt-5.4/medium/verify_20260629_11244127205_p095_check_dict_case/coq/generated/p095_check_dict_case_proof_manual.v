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
From SimpleC.EE.CAV.verify_20260629_11244127205_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260629_11244127205_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma proof_of_check_dict_case_safety_wit_31_split_goal_1 : check_dict_case_safety_wit_31_split_goal_1.
Proof.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_31_split_goal_2 : check_dict_case_safety_wit_31_split_goal_2.
Proof.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_31 : check_dict_case_safety_wit_31.
Proof.
  left.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_32_split_goal_1 : check_dict_case_safety_wit_32_split_goal_1.
Proof.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_32_split_goal_2 : check_dict_case_safety_wit_32_split_goal_2.
Proof.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_32 : check_dict_case_safety_wit_32.
Proof.
  left.
  pre_process_default.
  match goal with
  | Hscan : scan_state_z _ _ _ _ _ |- _ => unfold scan_state_z in Hscan
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_1 : check_dict_case_safety_wit_36_split_goal_1.
Proof.
  pre_process_default.
  match goal with
  | Hwf : rows_well_formed_z _ _ |- _ =>
      destruct Hwf as [_ Hwf];
      specialize (Hwf k ltac:(lia));
      destruct Hwf as [Hlen _]
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_2 : check_dict_case_safety_wit_36_split_goal_2.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Proof.
  left.
  pre_process_default.
  match goal with
  | Hwf : rows_well_formed_z _ _ |- _ =>
      destruct Hwf as [_ Hwf];
      specialize (Hwf k ltac:(lia));
      destruct Hwf as [Hlen _]
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof.
  pre_process_default.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z,
         scanned_char_z, scanned_position_z.
  entailer!.
  - split; [lia|].
    intros [r [j [[_ [[Hr|[-> Hj]] _]] _]]]; lia.
  - split; [lia|].
    intros [r [j [[_ [[Hr|[-> Hj]] _]] _]]]; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  right.
  pre_process_default.
  entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z,
         scanned_char_z, scanned_position_z.
  entailer!.
  - split; [lia|].
    intros [r [j [[_ [[Hr|[-> Hj]] _]] _]]]; lia.
  - split; [lia|].
    intros [r [j [[_ [[Hr|[-> Hj]] _]] _]]]; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial : check_dict_case_entail_wit_2_split_goal_spatial.
Proof.
  pre_process_default.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    keys_pre k dict_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr
      (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil))
        (Znth k rows nil)).
    entailer!;
      try match goal with
      | H : forall r : Z, 0 <= r < ?n ->
            0 < Zlength (Znth r ?rows nil) <= 101 /\ _,
        Hr : 0 <= ?r < ?n |- _ => destruct (H r Hr); lia
      end.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof.
  pre_process_default.
  match goal with
  | Hwf : rows_well_formed_z _ _ |- _ =>
      destruct Hwf as [_ Hwf];
      specialize (Hwf k ltac:(lia));
      destruct Hwf as [Hlen _]
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  right.
  pre_process_default.
  match goal with
  | Hwf : rows_well_formed_z _ _ |- _ =>
      destruct Hwf as [_ Hwf];
      specialize (Hwf k ltac:(lia));
      destruct Hwf as [Hlen _]
  end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : check_dict_case_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_2 : check_dict_case_entail_wit_5_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_3 : check_dict_case_entail_wit_5_1_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_4 : check_dict_case_entail_wit_5_1_split_goal_4.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_5 : check_dict_case_entail_wit_5_1_split_goal_5.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_6 : check_dict_case_entail_wit_5_1_split_goal_6.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : check_dict_case_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_2 : check_dict_case_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_3 : check_dict_case_entail_wit_5_2_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_4 : check_dict_case_entail_wit_5_2_split_goal_4.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_5 : check_dict_case_entail_wit_5_2_split_goal_5.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_6 : check_dict_case_entail_wit_5_2_split_goal_6.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_1 : check_dict_case_entail_wit_5_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_2 : check_dict_case_entail_wit_5_3_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_3 : check_dict_case_entail_wit_5_3_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_4 : check_dict_case_entail_wit_5_3_split_goal_4.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_5 : check_dict_case_entail_wit_5_3_split_goal_5.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3_split_goal_6 : check_dict_case_entail_wit_5_3_split_goal_6.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_3 : check_dict_case_entail_wit_5_3.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_1 : check_dict_case_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_2 : check_dict_case_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_1 : check_dict_case_entail_wit_6_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_2 : check_dict_case_entail_wit_6_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_2 : check_dict_case_entail_wit_7_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_2 : check_dict_case_entail_wit_7_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_entail_wit_9_split_goal_1 : check_dict_case_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_split_goal_spatial : check_dict_case_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9 : check_dict_case_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof. Admitted. 

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof. Admitted. 
