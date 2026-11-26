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
From SimpleC.EE.CAV.verify_20260722_0329425078_p106_f Require Import p106_f_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p106_f.
Local Open Scope sac.

(** safety_wit_4: s + (i+1) in int range *)
Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  - assert (Htri : triangular (i + 1) = triangular i + (i + 1)).
    { unfold triangular.
      change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
      change (triangular_fuel (S (Z.to_nat i)) (i + 1))
        with (if Z.leb (i + 1) 0 then 0
              else triangular_fuel (Z.to_nat i) ((i + 1) - 1) + (i + 1)).
      destruct (Z.leb (i + 1) 0) eqn:Heq.
      + apply Z.leb_le in Heq. lia.
      + replace ((i + 1) - 1) with i by lia. reflexivity. }
    match goal with H : s = triangular i |- _ => rewrite H end.
    rewrite <- Htri.
    match goal with H : f_seq_int_range _ |- _ =>
      destruct (H (i + 1) ltac:(lia)) as [_ [Hrange _]] end.
    lia.
  - assert (Htri : triangular (i + 1) = triangular i + (i + 1)).
    { unfold triangular.
      change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
      change (triangular_fuel (S (Z.to_nat i)) (i + 1))
        with (if Z.leb (i + 1) 0 then 0
              else triangular_fuel (Z.to_nat i) ((i + 1) - 1) + (i + 1)).
      destruct (Z.leb (i + 1) 0) eqn:Heq.
      + apply Z.leb_le in Heq. lia.
      + replace ((i + 1) - 1) with i by lia. reflexivity. }
    match goal with H : s = triangular i |- _ => rewrite H end.
    rewrite <- Htri.
    match goal with H : f_seq_int_range _ |- _ =>
      destruct (H (i + 1) ltac:(lia)) as [_ [Hrange _]] end.
    lia.
Qed.

(** safety_wit_7: p * (i+1) in int range *)
Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  - assert (Hfact : factorial (i + 1) = factorial i * (i + 1)).
    { unfold factorial.
      change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
      change (factorial_fuel_106 (S (Z.to_nat i)) (i + 1))
        with (if Z.leb (i + 1) 1 then 1
              else (i + 1) * factorial_fuel_106 (Z.to_nat i) ((i + 1) - 1)).
      destruct (Z.leb (i + 1) 1) eqn:Heq.
      + apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. reflexivity.
      + replace ((i + 1) - 1) with i by lia. lia. }
    match goal with H : p = factorial i |- _ => rewrite H end.
    rewrite <- Hfact.
    match goal with H : f_seq_int_range _ |- _ =>
      destruct (H (i + 1) ltac:(lia)) as [_ [_ Hrange]] end.
    lia.
  - assert (Hfact : factorial (i + 1) = factorial i * (i + 1)).
    { unfold factorial.
      change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
      change (factorial_fuel_106 (S (Z.to_nat i)) (i + 1))
        with (if Z.leb (i + 1) 1 then 1
              else (i + 1) * factorial_fuel_106 (Z.to_nat i) ((i + 1) - 1)).
      destruct (Z.leb (i + 1) 1) eqn:Heq.
      + apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. reflexivity.
      + replace ((i + 1) - 1) with i by lia. lia. }
    match goal with H : p = factorial i |- _ => rewrite H end.
    rewrite <- Hfact.
    match goal with H : f_seq_int_range _ |- _ =>
      destruct (H (i + 1) ltac:(lia)) as [_ [_ Hrange]] end.
    lia.
Qed.

(** entail_wit_1: loop init *)
Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - match goal with H : n_pre = n0 |- _ => rewrite H end.
    sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 n0).
    + cancel (IntArray.undef_seg retval_2 0 n0).
      rewrite IntArray.undef_seg_empty.
      rewrite IntArray.seg_empty.
      entailer!.
    + lia.
  - split_pures; dump_pre_spatial; auto; try lia.
Qed.

(** entail_wit_2_1: loop step, even branch *)
Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  Exists (l_prefix_2 ++ (p * (i + 1) :: nil)).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Htri : triangular (i + 1) = triangular i + (i + 1)).
      { unfold triangular.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (triangular_fuel (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 0 then 0
                else triangular_fuel (Z.to_nat i) ((i + 1) - 1) + (i + 1)).
        destruct (Z.leb (i + 1) 0) eqn:Heq.
        + apply Z.leb_le in Heq. lia.
        + replace ((i + 1) - 1) with i by lia. reflexivity. }
      lia.
    + dump_pre_spatial.
      assert (Hfact : factorial (i + 1) = factorial i * (i + 1)).
      { unfold factorial.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (factorial_fuel_106 (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 1 then 1
                else (i + 1) * factorial_fuel_106 (Z.to_nat i) ((i + 1) - 1)).
        destruct (Z.leb (i + 1) 1) eqn:Heq.
        + apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. reflexivity.
        + replace ((i + 1) - 1) with i by lia. lia. }
      lia.
    + dump_pre_spatial.
      (* Prove: l_prefix_2 ++ [p*(i+1)] = sublist(0, i+1, f_seq(n0)) *)
      assert (Hflen : Zlength (f_seq n0) = n0).
      { rewrite Zlength_correct. unfold f_seq.
        rewrite length_map, Zseq_length.
        rewrite Z2Nat.id by lia. lia. }
      assert (Hsub_split :
        sublist 0 (i + 1) (f_seq n0) = sublist 0 i (f_seq n0) ++ sublist i (i + 1) (f_seq n0)).
      { apply (@sublist_split Z 0 (i + 1) i (f_seq n0)); [lia | split; [lia | lia]]. }
      assert (Hsub_single : sublist i (i + 1) (f_seq n0) = ((Znth i (f_seq n0) 0) :: nil)).
      { apply (@sublist_single Z 0 i (f_seq n0)). split; [lia | lia]. }
      assert (Hznth : Znth i (f_seq n0) 0 = f_elem (i + 1)).
      { assert (HnthZseq : forall (m : nat) (st : Z) (k : nat),
          (k < m)%nat -> nth k (Zseq st m) 0 = st + Z.of_nat k).
        { induction m; intros st k Hk.
          - simpl. lia.
          - destruct k as [|k'].
            + simpl. lia.
            + simpl. specialize (IHm (Z.succ st) k' ltac:(lia)).
              rewrite IHm. lia. }
        assert (Hin : 0 <= i < Zlength (f_seq n0)).
        { split; [lia | lia]. }
        rewrite (Znth_indep _ _ _ (f_elem 1) Hin).
        unfold f_seq, Znth.
        replace (f_elem 1) with ((fun j : Z => f_elem (j + 1)) 0) by reflexivity.
        rewrite (map_nth (fun j : Z => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0)) 0 (Z.to_nat i)).
        simpl.
        apply f_equal.
        assert (Hin' : (Z.to_nat i < Z.to_nat n0)%nat).
        { assert (Hiff := Z2Nat.inj_lt i n0 ltac:(lia) ltac:(lia)).
          rewrite <- Hiff. lia. }
        rewrite (HnthZseq (Z.to_nat n0) 0 (Z.to_nat i) Hin').
        rewrite Z2Nat.id by lia. lia. }
      rewrite Hsub_split, Hsub_single, Hznth.
      (* f_elem (i+1) = factorial(i+1) since (i+1)%2 = 0 *)
      unfold f_elem.
      assert (Heven : Z.even (i + 1) = true).
      { rewrite Zeven_mod. rewrite <- (Z.rem_mod_nonneg (i+1) 2) by lia. rewrite H. reflexivity. }
      rewrite Heven.
      (* factorial(i+1) = factorial(i) * (i+1) = p * (i+1) *)
      assert (Hfact : factorial (i + 1) = factorial i * (i + 1)).
      { unfold factorial.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (factorial_fuel_106 (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 1 then 1
                else (i + 1) * factorial_fuel_106 (Z.to_nat i) ((i + 1) - 1)).
        destruct (Z.leb (i + 1) 1) eqn:Heq2.
        + apply Z.leb_le in Heq2. assert (i = 0) by lia. subst i. reflexivity.
        + replace ((i + 1) - 1) with i by lia. lia. }
      rewrite Hfact.
      match goal with H : l_prefix_2 = sublist 0 i (f_seq n0) |- _ => rewrite H end.
      match goal with H : p = factorial i |- _ => rewrite H end.
      reflexivity.
Qed.

(** entail_wit_2_2: loop step, odd branch *)
Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  Exists (l_prefix_2 ++ (s + (i + 1) :: nil)).
  split_pure_spatial.
  - entailer!.
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      assert (Htri : triangular (i + 1) = triangular i + (i + 1)).
      { unfold triangular.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (triangular_fuel (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 0 then 0
                else triangular_fuel (Z.to_nat i) ((i + 1) - 1) + (i + 1)).
        destruct (Z.leb (i + 1) 0) eqn:Heq.
        + apply Z.leb_le in Heq. lia.
        + replace ((i + 1) - 1) with i by lia. reflexivity. }
      lia.
    + dump_pre_spatial.
      assert (Hfact : factorial (i + 1) = factorial i * (i + 1)).
      { unfold factorial.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (factorial_fuel_106 (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 1 then 1
                else (i + 1) * factorial_fuel_106 (Z.to_nat i) ((i + 1) - 1)).
        destruct (Z.leb (i + 1) 1) eqn:Heq.
        + apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. reflexivity.
        + replace ((i + 1) - 1) with i by lia. lia. }
      lia.
    + dump_pre_spatial.
      assert (Hflen : Zlength (f_seq n0) = n0).
      { rewrite Zlength_correct. unfold f_seq.
        rewrite length_map, Zseq_length.
        rewrite Z2Nat.id by lia. lia. }
      assert (Hsub_split :
        sublist 0 (i + 1) (f_seq n0) = sublist 0 i (f_seq n0) ++ sublist i (i + 1) (f_seq n0)).
      { apply (@sublist_split Z 0 (i + 1) i (f_seq n0)); [lia | split; [lia | lia]]. }
      assert (Hsub_single : sublist i (i + 1) (f_seq n0) = ((Znth i (f_seq n0) 0) :: nil)).
      { apply (@sublist_single Z 0 i (f_seq n0)). split; [lia | lia]. }
      assert (Hznth : Znth i (f_seq n0) 0 = f_elem (i + 1)).
      { assert (HnthZseq : forall (m : nat) (st : Z) (k : nat),
          (k < m)%nat -> nth k (Zseq st m) 0 = st + Z.of_nat k).
        { induction m; intros st k Hk.
          - simpl. lia.
          - destruct k as [|k'].
            + simpl. lia.
            + simpl. specialize (IHm (Z.succ st) k' ltac:(lia)).
              rewrite IHm. lia. }
        assert (Hin : 0 <= i < Zlength (f_seq n0)).
        { split; [lia | lia]. }
        rewrite (Znth_indep _ _ _ (f_elem 1) Hin).
        unfold f_seq, Znth.
        replace (f_elem 1) with ((fun j : Z => f_elem (j + 1)) 0) by reflexivity.
        rewrite (map_nth (fun j : Z => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0)) 0 (Z.to_nat i)).
        simpl.
        apply f_equal.
        assert (Hin' : (Z.to_nat i < Z.to_nat n0)%nat).
        { assert (Hiff := Z2Nat.inj_lt i n0 ltac:(lia) ltac:(lia)).
          rewrite <- Hiff. lia. }
        rewrite (HnthZseq (Z.to_nat n0) 0 (Z.to_nat i) Hin').
        rewrite Z2Nat.id by lia. lia. }
      rewrite Hsub_split, Hsub_single, Hznth.
      (* f_elem (i+1) = triangular(i+1) since (i+1)%2 <> 0 *)
      unfold f_elem.
      assert (Hodd : Z.even (i + 1) = false).
      { rewrite Zeven_mod.
        rewrite <- (Z.rem_mod_nonneg (i+1) 2) by lia.
        destruct (Zeq_bool (Z.rem (i + 1) 2) 0) eqn:Heq.
        - exfalso. apply H. apply Zeq_bool_eq. exact Heq.
        - reflexivity. }
      rewrite Hodd.
      assert (Htri : triangular (i + 1) = triangular i + (i + 1)).
      { unfold triangular.
        change (Z.to_nat (i + 1)) with (Z.to_nat (Z.succ i)). rewrite Z2Nat.inj_succ by lia.
        change (triangular_fuel (S (Z.to_nat i)) (i + 1))
          with (if Z.leb (i + 1) 0 then 0
                else triangular_fuel (Z.to_nat i) ((i + 1) - 1) + (i + 1)).
        destruct (Z.leb (i + 1) 0) eqn:Heq2.
        + apply Z.leb_le in Heq2. lia.
        + replace ((i + 1) - 1) with i by lia. reflexivity. }
      rewrite Htri.
      match goal with H : l_prefix_2 = sublist 0 i (f_seq n0) |- _ => rewrite H end.
      match goal with H : s = triangular i |- _ => rewrite H end.
      reflexivity.
Qed.

(** return_wit_1: loop exit to postcondition *)
Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  Exists (sublist 0 n0 (f_seq n0)).
  Exists n0.
  Exists data_2.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full data_2 0 n0 l_prefix).
    match goal with H : l_prefix = sublist 0 n0 (f_seq n0) |- _ => rewrite H end.
    replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
    rewrite Z.sub_0_r.
    entailer!.
  - split_pures.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; auto.
    + dump_pre_spatial; reflexivity.
    + dump_pre_spatial.
      assert (Hflen : Zlength (f_seq n0) = n0).
      { rewrite Zlength_correct. unfold f_seq.
        rewrite length_map, Zseq_length.
        rewrite Z2Nat.id by lia. lia. }
      rewrite Zlength_sublist0; [|lia].
      reflexivity.
    + dump_pre_spatial.
      assert (Hflen : Zlength (f_seq n0) = n0).
      { rewrite Zlength_correct. unfold f_seq.
        rewrite length_map, Zseq_length.
        rewrite Z2Nat.id by lia. lia. }
      rewrite sublist_self by lia.
      reflexivity.
    + dump_pre_spatial.
      unfold problem_106_spec.
      split; [lia |].
      assert (Hflen : Zlength (f_seq n0) = n0).
      { rewrite Zlength_correct. unfold f_seq.
        rewrite length_map, Zseq_length.
        rewrite Z2Nat.id by lia. lia. }
      rewrite sublist_self by lia.
      reflexivity.
Qed.
