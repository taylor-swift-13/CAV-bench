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
From SimpleC.EE.CAV.verify_20260710_02565312219_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; try lia.
  all: match goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      unfold tri_seq_int_range in Htri;
      destruct Htri as [_ Hrange];
      specialize (Hrange i ltac:(lia));
      lia
  end.
Qed.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Htri_seq :
              forall k,
                0 <= k < n + 1 ->
                Znth k (tri_sequence n) 0 = tri k)
      by (intros k Hk;
          unfold tri_sequence, Znth;
          rewrite map_nth_len with (dy := 0%Z);
          [| rewrite Zseq_length; lia];
          rewrite Zseq_nth by lia;
          rewrite Z2Nat.id by lia;
          reflexivity)
  end.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      pose proof (proj2 Htri i ltac:(lia)) as Hrange_i
  end.
  split_pures; dump_pre_spatial.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Htri_seq by lia.
  all: rewrite Htri_seq by lia.
  all: replace (i - 1 - 0) with (i - 1) by lia.
  all: replace (i - 2 - 0) with (i - 2) by lia.
  all: lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Htri_seq :
              forall k,
                0 <= k < n + 1 ->
                Znth k (tri_sequence n) 0 = tri k)
      by (intros k Hk;
          unfold tri_sequence, Znth;
          rewrite map_nth_len with (dy := 0%Z);
          [| rewrite Zseq_length; lia];
          rewrite Zseq_nth by lia;
          rewrite Z2Nat.id by lia;
          reflexivity)
  end.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      pose proof (proj1 Htri (i - 2) ltac:(lia)) as Hval_im2;
      pose proof (proj2 Htri i ltac:(lia)) as Hrange_i
  end.
  assert (Htri_even : tri (i - 1) = 1 + (i - 1) ÷ 2).
  { assert (Hodd_i : Z.odd i = true).
    { destruct (Z.odd i) eqn:Hiodd; [reflexivity|].
      exfalso.
      apply H.
      rewrite Z.rem_mod_nonneg by lia.
      rewrite (Zmod_odd i), Hiodd.
      reflexivity. }
    assert (Heven_im1 : Z.even (i - 1) = true).
    { replace (i - 1) with (Z.pred i) by lia.
      rewrite Z.even_pred.
      exact Hodd_i. }
    assert (Hnat_ge2 : (2 <= Z.to_nat (i - 1))%nat).
    { apply Nat2Z.inj_le.
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hi_ne_2 : i <> 2).
      { intro Hi2.
        subst i.
        vm_compute in Hodd_i.
        discriminate. }
      lia. }
    unfold tri.
    destruct (Z.to_nat (i - 1)) as [| [| k]] eqn:Hi; try lia.
    simpl.
    destruct ((i - 1 =? 0)%Z) eqn:Heq0.
    { apply Z.eqb_eq in Heq0. lia. }
    destruct ((i - 1 =? 1)%Z) eqn:Heq1.
    { apply Z.eqb_eq in Heq1. lia. }
    rewrite Heven_im1.
    reflexivity. }
  assert (Htri_even_lb : 1 <= tri (i - 1)).
  { rewrite Htri_even.
    assert (0 <= (i - 1) ÷ 2) by (apply Z.quot_pos; lia).
    lia. }
  assert (Hquot_nonneg : 0 <= (i + 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  split_pures; dump_pre_spatial.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Htri_seq by lia.
  all: rewrite Htri_seq by lia.
  all: replace (i - 1 - 0) with (i - 1) by lia.
  all: replace (i - 2 - 0) with (i - 2) by lia.
  all: lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Htri_seq :
              forall k,
                0 <= k < n + 1 ->
                Znth k (tri_sequence n) 0 = tri k)
      by (intros k Hk;
          unfold tri_sequence, Znth;
          rewrite map_nth_len with (dy := 0%Z);
          [| rewrite Zseq_length; lia];
          rewrite Zseq_nth by lia;
          rewrite Z2Nat.id by lia;
          reflexivity)
  end.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      pose proof (proj1 Htri (i - 2) ltac:(lia)) as Hval_im2;
      pose proof (proj2 Htri i ltac:(lia)) as Hrange_i
  end.
  assert (Htri_even : tri (i - 1) = 1 + (i - 1) ÷ 2).
  { assert (Hodd_i : Z.odd i = true).
    { destruct (Z.odd i) eqn:Hiodd; [reflexivity|].
      exfalso.
      apply H.
      rewrite Z.rem_mod_nonneg by lia.
      rewrite (Zmod_odd i), Hiodd.
      reflexivity. }
    assert (Heven_im1 : Z.even (i - 1) = true).
    { replace (i - 1) with (Z.pred i) by lia.
      rewrite Z.even_pred.
      exact Hodd_i. }
    assert (Hnat_ge2 : (2 <= Z.to_nat (i - 1))%nat).
    { apply Nat2Z.inj_le.
      simpl.
      rewrite Z2Nat.id by lia.
      assert (Hi_ne_2 : i <> 2).
      { intro Hi2.
        subst i.
        vm_compute in Hodd_i.
        discriminate. }
      lia. }
    unfold tri.
    destruct (Z.to_nat (i - 1)) as [| [| k]] eqn:Hi; try lia.
    simpl.
    destruct ((i - 1 =? 0)%Z) eqn:Heq0.
    { apply Z.eqb_eq in Heq0. lia. }
    destruct ((i - 1 =? 1)%Z) eqn:Heq1.
    { apply Z.eqb_eq in Heq1. lia. }
    rewrite Heven_im1.
    reflexivity. }
  assert (Htri_even_lb : 1 <= tri (i - 1)).
  { rewrite Htri_even.
    assert (0 <= (i - 1) ÷ 2) by (apply Z.quot_pos; lia).
    lia. }
  assert (Hquot_nonneg : 0 <= (i + 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  split_pures; dump_pre_spatial.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Znth_sublist0 by lia.
  all: rewrite Htri_seq by lia.
  all: rewrite Htri_seq by lia.
  all: replace (i - 1 - 0) with (i - 1) by lia.
  all: replace (i - 2 - 0) with (i - 2) by lia.
  all: lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  match goal with
  | H : ?n_pre = 0 |- _ => subst n_pre
  end.
  assert (n0 = 0) by lia.
  subst n0.
  split_pure_spatial.
  - cancel.
    replace (1 - 0) with 1 by lia.
    rewrite IntArray.undef_seg_empty.
    rewrite sepcon_emp_equiv.
    sep_apply (IntArray.seg_single retval_2 0 1).
    sep_apply (IntArray.seg_to_full retval_2 0 1 (1 :: nil)).
    simpl.
    replace (retval_2 + 0) with retval_2 by lia.
    change (tri_sequence 0) with (1 :: nil).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p130_tri_entail_wit_2 : p130_tri_entail_wit_2.
Proof.
  pre_process.
  match goal with
  | H : ?n_pre = n0 |- _ => subst n_pre
  end.
  assert (Hlen : Zlength (tri_sequence n0) = n0 + 1).
  { unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia. }
  assert (Hprefix2 : sublist 0 2 (tri_sequence n0) = 1 :: 3 :: nil).
  { rewrite (sublist_split 0 2 1 (tri_sequence n0)) by lia.
    change (sublist 0 1 (tri_sequence n0))
      with (sublist 0 (0 + 1) (tri_sequence n0)).
    rewrite (sublist_single 0 0 (tri_sequence n0)) by lia.
    change (sublist 1 2 (tri_sequence n0))
      with (sublist 1 (1 + 1) (tri_sequence n0)).
    rewrite (sublist_single 0 1 (tri_sequence n0)) by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z); [| rewrite Zseq_length; lia].
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    rewrite map_nth_len with (dy := 0%Z); [| rewrite Zseq_length; lia].
    rewrite Zseq_nth by lia.
    replace (Z.of_nat (Z.to_nat 1)) with 1 by lia.
    simpl.
    reflexivity. }
  split_pure_spatial.
  - cancel.
    rewrite Hprefix2.
    sep_apply (IntArray.seg_single retval_2 0 1).
    sep_apply (IntArray.seg_single retval_2 1 3).
    rewrite logic_equiv_sepcon_assoc.
    rewrite (logic_equiv_sepcon_comm
               (IntArray.seg retval_2 1 (1 + 1) (3 :: nil))
               (IntArray.seg retval_2 0 (0 + 1) (1 :: nil))).
    sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2 (1 :: nil) (3 :: nil)); try lia.
    simpl.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p130_tri_entail_wit_3 : p130_tri_entail_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p130_tri_entail_wit_4_1 : p130_tri_entail_wit_4_1.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Hlen : Zlength (tri_sequence n) = n + 1)
  end.
  { unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia. }
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Htri_seq :
          forall k,
            0 <= k < n + 1 ->
            Znth k (tri_sequence n) 0 = tri k)
  end.
  { intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: rewrite Zseq_length; lia.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  assert (Htri_even : tri i = 1 + i ÷ 2).
  { assert (Heven_i : Z.even i = true).
    { destruct (Z.even i) eqn:Hei; [reflexivity|].
      exfalso.
      rewrite Z.rem_mod_nonneg in H by lia.
      rewrite (Zmod_odd i), (Zodd_even_bool i), Hei in H.
      discriminate. }
    assert (Hnat_ge2 : (2 <= Z.to_nat i)%nat).
    { apply Nat2Z.inj_le.
      simpl.
      rewrite Z2Nat.id by lia.
      lia. }
    unfold tri.
    destruct (Z.to_nat i) as [| [| k]] eqn:Hi; try lia.
    simpl.
    destruct ((i =? 0)%Z) eqn:Heq0.
    { apply Z.eqb_eq in Heq0. lia. }
    destruct ((i =? 1)%Z) eqn:Heq1.
    { apply Z.eqb_eq in Heq1. nia. }
    rewrite Heven_i.
    reflexivity. }
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Hextend :
          sublist 0 (i + 1) (tri_sequence n) =
          sublist 0 i (tri_sequence n) ++ (1 + i ÷ 2) :: nil)
  end.
  { rewrite (sublist_split 0 (i + 1) i (tri_sequence _)) by lia.
    rewrite (sublist_single 0 i (tri_sequence _)) by lia.
    rewrite Htri_seq by lia.
    rewrite Htri_even.
    reflexivity. }
  split_pure_spatial.
  - rewrite Hextend.
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_4_2 : p130_tri_entail_wit_4_2.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Hlen : Zlength (tri_sequence n) = n + 1)
  end.
  { unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia. }
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Htri_seq :
          forall k,
            0 <= k < n + 1 ->
            Znth k (tri_sequence n) 0 = tri k)
  end.
  { intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: rewrite Zseq_length; lia.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity. }
  assert (Heven_nat_bridge : forall n, Z.even (Z.of_nat n) = Nat.even n).
  { apply Nat.pair_induction.
    - intros x y ->. reflexivity.
    - reflexivity.
    - reflexivity.
    - intros n IH _.
      replace (Z.of_nat (S (S n))) with (Z.succ (Z.succ (Z.of_nat n))) by lia.
      rewrite Z.even_succ_succ, Nat.even_succ_succ.
      exact IH. }
  assert (Hquot2_nat_bridge : forall n, Z.of_nat n ÷ 2 = Z.of_nat (n / 2)).
  { intro n.
    rewrite Z.quot_div_nonneg by lia.
    rewrite Nat2Z.inj_div by lia.
    reflexivity. }
  assert (Htri_nat_enough :
      forall n fuel,
        (n <= fuel)%nat ->
        tri_fuel fuel (Z.of_nat n) = Z.of_nat (tri_nat n)).
  { set (P :=
        fun n =>
          forall fuel,
            (n <= fuel)%nat ->
            tri_fuel fuel (Z.of_nat n) = Z.of_nat (tri_nat n)).
    assert (HP : forall n, P n).
    { apply Nat.pair_induction.
      - intros x y ->. reflexivity.
      - intros fuel _. destruct fuel; reflexivity.
      - intros fuel Hle. destruct fuel; [lia|]. reflexivity.
      - intros n IH _ fuel Hle.
        destruct fuel as [|fuel]; [lia|].
        cbn [tri_nat tri_fuel].
        destruct ((Z.of_nat (S (S n)) =? 0)%Z) eqn:Heq0.
        { apply Z.eqb_eq in Heq0. lia. }
        destruct ((Z.of_nat (S (S n)) =? 1)%Z) eqn:Heq1.
        { apply Z.eqb_eq in Heq1. lia. }
        rewrite Heven_nat_bridge.
        destruct (Nat.even (S (S n))) eqn:Heven.
        + rewrite Hquot2_nat_bridge.
          rewrite Nat2Z.inj_add.
          lia.
        + replace (Z.of_nat (S (S n)) - 2) with (Z.of_nat n) by lia.
          rewrite IH by lia.
          replace (Z.of_nat (S (S n)) - 1) with (Z.of_nat (S n)) by lia.
          replace (Z.of_nat (S (S n)) + 1) with (Z.of_nat (S (S (S n)))) by lia.
          rewrite !Hquot2_nat_bridge.
          repeat rewrite Nat2Z.inj_add.
          assert (Hhalf_prev : ((S (S n) - 1) / 2)%nat = (S n / 2)%nat).
          { simpl. reflexivity. }
          assert (Hhalf_next : ((S (S n) + 1) / 2)%nat = (S (S (S n)) / 2)%nat).
          { simpl. reflexivity. }
          rewrite Hhalf_prev, Hhalf_next.
          lia. }
    intros n fuel Hle.
    apply HP; exact Hle. }
  assert (Htri_odd :
      tri i =
      tri (i - 1) + tri (i - 2) + 1 + (i + 1) ÷ 2).
  { assert (Hodd_i : Z.odd i = true).
    { destruct (Z.odd i) eqn:Hiodd; [reflexivity|].
      exfalso.
      apply H.
      rewrite Z.rem_mod_nonneg by lia.
      rewrite (Zmod_odd i), Hiodd.
      reflexivity. }
    destruct (Z.to_nat i) as [| [| k]] eqn:Hi; try lia.
    assert (HiZ : i = Z.of_nat (S (S k))).
    { apply (f_equal Z.of_nat) in Hi.
      rewrite Z2Nat.id in Hi by lia.
      exact Hi. }
    assert (Heven_i_nat : Nat.even (S (S k)) = false).
    { rewrite HiZ in Hodd_i.
      rewrite Zodd_even_bool, Heven_nat_bridge in Hodd_i.
      destruct (Nat.even (S (S k))) eqn:Heven; simpl in Hodd_i.
      - discriminate.
      - exact Heven. }
    assert (Htri_i : tri i = Z.of_nat (tri_nat (S (S k)))).
    { rewrite HiZ.
      unfold tri.
      rewrite Z2Nat.id by lia.
      apply Htri_nat_enough.
      lia. }
    assert (Htri_im1 : tri (i - 1) = Z.of_nat (tri_nat (S k))).
    { replace (i - 1) with (Z.of_nat (S k)) by lia.
      unfold tri.
      rewrite Z2Nat.id by lia.
      apply Htri_nat_enough.
      lia. }
    assert (Htri_im2 : tri (i - 2) = Z.of_nat (tri_nat k)).
    { replace (i - 2) with (Z.of_nat k) by lia.
      unfold tri.
      rewrite Z2Nat.id by lia.
      apply Htri_nat_enough.
      lia. }
    assert (Heven_k : Nat.even k = false).
    { rewrite <- Nat.even_succ_succ.
      exact Heven_i_nat. }
    assert (Heven_sk : Nat.even (S k) = true).
    { rewrite Nat.even_succ, Nat.negb_even, Heven_k.
      reflexivity. }
    replace (i + 1) with (Z.of_nat (S (S (S k)))) by lia.
    rewrite Htri_i, Htri_im1, Htri_im2.
    cbn [tri_nat].
    rewrite Heven_i_nat, Heven_sk.
    rewrite Hquot2_nat_bridge.
    repeat rewrite Nat2Z.inj_add.
    change (((S (S k) - 1) / 2)%nat) with ((S k / 2)%nat).
    change (((S (S k) + 1) / 2)%nat) with (((S (S (S k))) / 2)%nat).
    lia. }
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Hextend :
          sublist 0 (i + 1) (tri_sequence n) =
          sublist 0 i (tri_sequence n) ++
          ((((Znth (i - 1) (sublist 0 i (tri_sequence n)) 0) +
             (Znth (i - 2) (sublist 0 i (tri_sequence n)) 0)) + 1) +
           (i + 1) ÷ 2) :: nil)
  end.
  { rewrite (sublist_split 0 (i + 1) i (tri_sequence _)) by lia.
    rewrite (sublist_single 0 i (tri_sequence _)) by lia.
    rewrite Htri_seq by lia.
    rewrite Znth_sublist0 by lia.
    rewrite Znth_sublist0 by lia.
    rewrite Htri_seq by lia.
    rewrite Htri_seq by lia.
    rewrite Htri_odd.
    reflexivity. }
  split_pure_spatial.
  - rewrite Hextend.
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_5 : p130_tri_entail_wit_5.
Proof.
  pre_process.
  lazymatch goal with
  | Htri : tri_seq_int_range ?n |- _ =>
      assert (Hi : i = n + 1) by lia;
      assert (Hlen : Zlength (tri_sequence n) = n + 1)
  end.
  { unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia. }
  split_pure_spatial.
  - rewrite Hi.
    rewrite IntArray.undef_seg_empty.
    lazymatch goal with
    | Htri : tri_seq_int_range ?n |- _ =>
        rewrite (sublist_self (tri_sequence n) (n + 1)) by exact Hlen
    end.
    replace (data + 0 * sizeof (INT)) with data by lia.
    lazymatch goal with
    | Htri : tri_seq_int_range ?n |- _ =>
        replace ((n + 1) - 0) with (n + 1) by lia;
        sep_apply (IntArray.seg_to_full data 0 (n + 1) (tri_sequence n))
    end.
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  pre_process.
  Exists (tri_sequence n0).
  Exists (n0 + 1).
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; auto; try lia).
    + dump_pre_spatial.
      unfold tri_sequence.
      rewrite Zlength_correct, map_length, Zseq_length.
      rewrite Z2Nat.id by lia.
      lia.
    + dump_pre_spatial.
      unfold problem_130_spec.
      split; auto.
Qed.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  pre_process.
  Exists (tri_sequence n0).
  Exists (n0 + 1).
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; auto; try lia).
    + dump_pre_spatial.
      unfold tri_sequence.
      rewrite Zlength_correct, map_length, Zseq_length.
      rewrite Z2Nat.id by lia.
      lia.
    + dump_pre_spatial.
      unfold problem_130_spec.
      split; auto.
Qed.
