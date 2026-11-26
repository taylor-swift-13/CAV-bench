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
From SimpleC.EE.CAV.verify_20260627_19575812204_p106_f Require Import p106_f_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p106_f.
Local Open Scope sac.

Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof.
  pre_process.
  assert (Htri_step : forall k, 0 <= k -> triangular (k + 1) = triangular k + (k + 1)).
  {
    intros k Hk.
    unfold triangular.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 0); [lia |].
    replace (k + 1 - 1) with k by lia.
    reflexivity.
  }
  split_pures; dump_pre_spatial;
  match goal with
  | Hs : s = triangular i, Hrange : f_seq_int_range n0 |- _ =>
      subst s;
      rewrite <- (Htri_step i ltac:(lia));
      destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
      lia
  end.
Qed. 

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  assert (Hfac_step : forall k, 0 <= k -> factorial (k + 1) = factorial k * (k + 1)).
  {
    intros k Hk.
    unfold factorial.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 1).
    - assert (k = 0) by lia. subst k. simpl. lia.
    - replace (k + 1 - 1) with k by lia. nia.
  }
  split_pures; dump_pre_spatial;
  match goal with
  | Hp : p = factorial i, Hrange : f_seq_int_range n0 |- _ =>
      subst p;
      rewrite <- (Hfac_step i ltac:(lia));
      destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
      lia
  end.
Qed. 

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  match goal with H : n_pre = n0 |- _ => subst n_pre end.
  assert (Hf_len : Zlength (f_seq n0) = n0).
  {
    unfold f_seq.
    rewrite Zlength_correct, length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  change (sublist 0 0 (f_seq n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int |-> n0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (IntArray.undef_seg retval_2 0 n0).
  - split_pures; dump_pre_spatial;
    try solve [
      assumption |
      lia |
      exact Hf_len |
      unfold triangular; simpl; lia |
      unfold factorial; simpl; lia |
      match goal with
      | Hrange : f_seq_int_range n0 |- _ -> _ =>
          intros _Hbase_step;
          destruct (Hrange 1 ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
          repeat split; lia
      end
    ].
    lazymatch goal with
    | Hrange : f_seq_int_range _ |- _ =>
        intros _Hbase_step;
        destruct (Hrange 1 ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
        change (0 + 1) with 1;
        repeat split; lia
    end.
Qed. 

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  assert (Htri_step : forall k, 0 <= k -> triangular (k + 1) = triangular k + (k + 1)).
  {
    intros k Hk.
    unfold triangular.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 0); [lia |].
    replace (k + 1 - 1) with k by lia.
    reflexivity.
  }
  assert (Hfac_step : forall k, 0 <= k -> factorial (k + 1) = factorial k * (k + 1)).
  {
    intros k Hk.
    unfold factorial.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 1).
    - assert (k = 0) by lia. subst k. simpl. lia.
    - replace (k + 1 - 1) with k by lia. nia.
  }
  assert (HZnth_f_seq : forall n j, 0 <= j < n -> Znth j (f_seq n) 0 = f_elem (j + 1)).
  {
    intros n j Hj.
    unfold f_seq.
    assert (HZnth_map : forall (A B: Type) (f: A -> B) (l: list A) (idx: Z) (da: A) (db: B),
      0 <= idx < Zlength l -> Znth idx (map f l) db = f (Znth idx l da)).
    {
      intros A B f l idx da db Hi.
      unfold Znth.
      rewrite (@nth_indep B (map f l) (Z.to_nat idx) db (f da)).
      - rewrite map_nth. reflexivity.
      - rewrite length_map.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    rewrite (HZnth_map Z Z (fun i0 => f_elem (i0 + 1)) (Zseq 0 (Z.to_nat n)) j 0 0).
    - unfold Znth.
      rewrite Zseq_nth by lia.
      rewrite Z2Nat.id by lia.
      reflexivity.
    - rewrite Zlength_correct, Zseq_length.
      rewrite Z2Nat.id by lia.
      lia.
  }
  assert (Heven : Z.even (i + 1) = true).
  {
    pose proof H as Hmod.
    rewrite Z.rem_mod_nonneg in Hmod by lia.
    rewrite Zmod_even in Hmod.
    destruct (Z.even (i + 1)); lia.
  }
  replace (sublist 0 (i + 1) (f_seq n0))
    with (sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    rewrite (sublist_single 0 i (f_seq n0)) by lia.
    rewrite (HZnth_f_seq n0 i ltac:(lia)).
    unfold f_elem.
    rewrite Heven.
    match goal with Hp : p = factorial i |- _ => subst p end.
    rewrite Hfac_step by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (IntArray.seg data 0 (i + 1)
      (sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
  - split_pures; dump_pre_spatial;
    try solve [
      assumption |
      lia |
      match goal with
      | Hs : s = triangular i |- s + (i + 1) = triangular (i + 1) =>
          subst s; rewrite Htri_step by lia; lia
      | Hp : p = factorial i |- p * (i + 1) = factorial (i + 1) =>
          subst p; rewrite Hfac_step by lia; nia
      | Hrange : f_seq_int_range n0 |- context [triangular (i + 1)] =>
          destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]]; lia
      | Hrange : f_seq_int_range n0 |- context [factorial (i + 1)] =>
          destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]]; lia
      | Hrange : f_seq_int_range n0 |- (i + 1 < n0 -> _) =>
          intros Hlt;
          destruct (Hrange ((i + 1) + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
          repeat split; lia
      end
    ].
Qed. 

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  assert (Htri_step : forall k, 0 <= k -> triangular (k + 1) = triangular k + (k + 1)).
  {
    intros k Hk.
    unfold triangular.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 0); [lia |].
    replace (k + 1 - 1) with k by lia.
    reflexivity.
  }
  assert (Hfac_step : forall k, 0 <= k -> factorial (k + 1) = factorial k * (k + 1)).
  {
    intros k Hk.
    unfold factorial.
    replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
    simpl.
    destruct (Z.leb_spec (k + 1) 1).
    - assert (k = 0) by lia. subst k. simpl. lia.
    - replace (k + 1 - 1) with k by lia. nia.
  }
  assert (HZnth_f_seq : forall n j, 0 <= j < n -> Znth j (f_seq n) 0 = f_elem (j + 1)).
  {
    intros n j Hj.
    unfold f_seq.
    assert (HZnth_map : forall (A B: Type) (f: A -> B) (l: list A) (idx: Z) (da: A) (db: B),
      0 <= idx < Zlength l -> Znth idx (map f l) db = f (Znth idx l da)).
    {
      intros A B f l idx da db Hi.
      unfold Znth.
      rewrite (@nth_indep B (map f l) (Z.to_nat idx) db (f da)).
      - rewrite map_nth. reflexivity.
      - rewrite length_map.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    rewrite (HZnth_map Z Z (fun i0 => f_elem (i0 + 1)) (Zseq 0 (Z.to_nat n)) j 0 0).
    - unfold Znth.
      rewrite Zseq_nth by lia.
      rewrite Z2Nat.id by lia.
      reflexivity.
    - rewrite Zlength_correct, Zseq_length.
      rewrite Z2Nat.id by lia.
      lia.
  }
  assert (Hodd : Z.even (i + 1) = false).
  {
    pose proof H as Hmod.
    rewrite Z.rem_mod_nonneg in Hmod by lia.
    rewrite Zmod_even in Hmod.
    destruct (Z.even (i + 1)); lia.
  }
  replace (sublist 0 (i + 1) (f_seq n0))
    with (sublist 0 i (f_seq n0) ++ (s + (i + 1)) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    rewrite (sublist_single 0 i (f_seq n0)) by lia.
    rewrite (HZnth_f_seq n0 i ltac:(lia)).
    unfold f_elem.
    rewrite Hodd.
    match goal with Hs : s = triangular i |- _ => subst s end.
    rewrite Htri_step by lia.
    reflexivity.
  }
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (IntArray.seg data 0 (i + 1)
      (sublist 0 i (f_seq n0) ++ (s + (i + 1)) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
  - split_pures; dump_pre_spatial;
    try solve [
      assumption |
      lia |
      match goal with
      | Hs : s = triangular i |- s + (i + 1) = triangular (i + 1) =>
          subst s; rewrite Htri_step by lia; lia
      | Hp : p = factorial i |- p * (i + 1) = factorial (i + 1) =>
          subst p; rewrite Hfac_step by lia; nia
      | Hrange : f_seq_int_range n0 |- context [triangular (i + 1)] =>
          destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]]; lia
      | Hrange : f_seq_int_range n0 |- context [factorial (i + 1)] =>
          destruct (Hrange (i + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]]; lia
      | Hrange : f_seq_int_range n0 |- (i + 1 < n0 -> _) =>
          intros Hlt;
          destruct (Hrange ((i + 1) + 1) ltac:(lia)) as [[? ?] [[? ?] [? ?]]];
          repeat split; lia
      end
    ].
Qed. 

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  Exists (f_seq n0) n0 data_2.
  match goal with Hlen : Zlength (f_seq n0) = n0 |- _ =>
    rewrite (sublist_self (f_seq n0) n0) by (symmetry; exact Hlen)
  end.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 (f_seq n0)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n0).
    cancel (IntArray.full data_2 n0 (f_seq n0)).
  - split_pures; dump_pre_spatial;
    try solve [
      assumption |
      lia |
      match goal with Hlen : Zlength (f_seq n0) = n0 |- n0 = Zlength (f_seq n0) =>
        symmetry; exact Hlen
      end |
      reflexivity |
      unfold problem_106_spec; split; [lia | reflexivity]
    ].
Qed. 
