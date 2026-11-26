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
From SimpleC.EE.CAV.verify_20260625_0814463392_p106_f Require Import p106_f_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p106_f.
Local Open Scope sac.

Lemma triangular_succ : forall i, 0 <= i -> triangular (i + 1) = triangular i + (i + 1).
Proof. intros i Hi. unfold triangular. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  2:{ rewrite Z2Nat.inj_add by lia. simpl. rewrite Nat.add_1_r. reflexivity. }
  simpl. destruct (Z.leb (i + 1) 0) eqn:Hle.
  - apply Z.leb_le in Hle. exfalso. lia.
  - replace (i + 1 - 1) with i by lia. reflexivity. Qed.

Lemma factorial_succ : forall i, 0 <= i -> factorial (i + 1) = factorial i * (i + 1).
Proof. intros i Hi. unfold factorial. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  2:{ rewrite Z2Nat.inj_add by lia. simpl. rewrite Nat.add_1_r. reflexivity. }
  simpl. destruct (Z.leb (i + 1) 1) eqn:Hle.
  - apply Z.leb_le in Hle. assert (i = 0) by lia. subst i. reflexivity.
  - replace (i + 1 - 1) with i by lia. ring. Qed.

Lemma Znth_f_seq : forall n i, 0 <= i -> i < n -> Znth i (f_seq n) 0 = f_elem (i + 1).
Proof. intros n i Hi0 Hilt. unfold f_seq, Znth.
  assert (Hn : 0 <= n) by lia.
  assert (Hinj : (Z.to_nat i < Z.to_nat n)%nat) by (apply (proj1 (Z2Nat.inj_lt i n Hi0 Hn)); exact Hilt).
  rewrite map_nth_len with (dx := 0) (dy := 0). 2:{ rewrite Zseq_length. exact Hinj. }
  cbn beta. rewrite Zseq_nth by exact Hinj. rewrite Z2Nat.id by exact Hi0. reflexivity. Qed.

Lemma Zlength_f_seq : forall n, 0 <= n -> Zlength (f_seq n) = n.
Proof. intros n Hn. unfold f_seq. rewrite Zlength_correct, length_map, Zseq_length. rewrite Z2Nat.id by exact Hn. reflexivity. Qed.

Lemma sublist_f_seq_step : forall n i, 0 <= i -> i < n ->
  sublist 0 (i + 1) (f_seq n) = sublist 0 i (f_seq n) ++ (f_elem (i + 1) :: nil)%list.
Proof. intros n i Hi0 Hilt. assert (Hlen : Zlength (f_seq n) = n) by (apply Zlength_f_seq; lia).
  rewrite (sublist_split 0 (i + 1) i (f_seq n)) by (repeat split; lia).
  rewrite (sublist_single 0 i (f_seq n)). 2:{ split; lia. }
  rewrite Znth_f_seq by lia. reflexivity. Qed.

Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof. pre_process. split_pures; dump_pre_spatial;
  (assert (Hs : triangular (i + 1) = triangular i + (i + 1)) by (apply triangular_succ; lia);
   match goal with H : f_seq_int_range ?x |- _ =>
     assert (Hc : 1 <= i + 1 <= x) by lia;
     specialize (H (i + 1) Hc); destruct H as [_ [Htri _]] end;
   match goal with H : ?sv = triangular ?x |- _ => rewrite H end;
   rewrite <- Hs; lia). Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof. pre_process. split_pures; dump_pre_spatial;
  (assert (Hf : factorial (i + 1) = factorial i * (i + 1)) by (apply factorial_succ; lia);
   match goal with H : f_seq_int_range ?x |- _ =>
     assert (Hc : 1 <= i + 1 <= x) by lia;
     specialize (H (i + 1) Hc); destruct H as [_ [_ Hfac]] end;
   match goal with H : ?pv = factorial ?x |- _ => rewrite H end;
   rewrite <- Hf; lia). Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof. pre_process. Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
    cancel (IntArray.undef_seg retval_2 0 n_pre).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (unfold triangular; simpl; reflexivity);
    try (unfold factorial; simpl; reflexivity);
    try (match goal with |- context[sublist 0 0 ?x] => rewrite (Zsublist_nil x 0 0) by lia; reflexivity end);
    try (simpl; reflexivity);
    try (match goal with H : ?a = ?b |- f_seq_int_range ?a => rewrite H; assumption end);
    try (match goal with H : ?a = ?b |- f_seq_int_range ?b => rewrite <- H; assumption end). Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof. pre_process.
  Exists (l_prefix_2 ++ (p * (i + 1) :: nil)%list).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_ptr).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
    cancel (IntArray.seg data_ptr 0 (i + 1) (app l_prefix_2 (cons (p * (i + 1)) nil))).
    cancel (IntArray.undef_seg data_ptr (i + 1) n_pre).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (Hs : triangular (i + 1) = triangular i + (i + 1)) by (apply triangular_succ; lia).
      match goal with H : ?sv = triangular ?x |- _ => rewrite H end.
      rewrite <- Hs. reflexivity.
    + assert (Hf : factorial (i + 1) = factorial i * (i + 1)) by (apply factorial_succ; lia).
      match goal with H : ?pv = factorial ?x |- _ => rewrite H end.
      rewrite <- Hf. reflexivity.
    + rewrite sublist_f_seq_step by lia.
      match goal with H : ?lp = sublist 0 ?x (f_seq ?y) |- _ => rewrite <- H end.
      assert (Hev : Z.even (i + 1) = true) by (rewrite Zquot.Zeven_rem, Z.eqb_eq; assumption).
      unfold f_elem. rewrite Hev.
      assert (Hf : factorial (i + 1) = factorial i * (i + 1)) by (apply factorial_succ; lia).
      rewrite Hf. match goal with H : ?pv = factorial ?x |- _ => rewrite <- H end. reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with H : Zlength ?lp = ?x |- _ => rewrite H end. lia.
    Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof. pre_process.
  Exists (l_prefix_2 ++ (s + (i + 1) :: nil)%list).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_ptr).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
    cancel (IntArray.seg data_ptr 0 (i + 1) (app l_prefix_2 (cons (s + (i + 1)) nil))).
    cancel (IntArray.undef_seg data_ptr (i + 1) n_pre).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (Hs : triangular (i + 1) = triangular i + (i + 1)) by (apply triangular_succ; lia).
      match goal with H : ?sv = triangular ?x |- _ => rewrite H end.
      rewrite <- Hs. reflexivity.
    + assert (Hf : factorial (i + 1) = factorial i * (i + 1)) by (apply factorial_succ; lia).
      match goal with H : ?pv = factorial ?x |- _ => rewrite H end.
      rewrite <- Hf. reflexivity.
    + rewrite sublist_f_seq_step by lia.
      match goal with H : ?lp = sublist 0 ?x (f_seq ?y) |- _ => rewrite <- H end.
      assert (Hod : Z.even (i + 1) = false) by (rewrite Zquot.Zeven_rem, Z.eqb_neq; assumption).
      unfold f_elem. rewrite Hod.
      assert (Hs : triangular (i + 1) = triangular i + (i + 1)) by (apply triangular_succ; lia).
      rewrite Hs. match goal with H : ?sv = triangular ?x |- _ => rewrite <- H end. reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with H : Zlength ?lp = ?x |- _ => rewrite H end. lia.
    Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof. pre_process.
  Exists l_prefix n_pre data_ptr.
  assert (Hi : i = n_pre) by lia. rewrite Hi in *.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_ptr 0 n_pre l_prefix).
  replace (data_ptr + 0 * sizeof ( INT )) with data_ptr by lia.
  replace (n_pre - 0) with n_pre by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_ptr).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> n_pre).
    cancel (IntArray.full data_ptr n_pre l_prefix).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + assert (Hfl : Zlength (f_seq n_pre) = n_pre) by (apply Zlength_f_seq; lia).
      rewrite (sublist_self (f_seq n_pre) n_pre) in H9 by exact (eq_sym Hfl).
      rewrite H9, <- H1. reflexivity.
    + assert (Hfl : Zlength (f_seq n_pre) = n_pre) by (apply Zlength_f_seq; lia).
      rewrite (sublist_self (f_seq n_pre) n_pre) in H9 by exact (eq_sym Hfl).
      rewrite H9, <- H1. unfold problem_106_spec. split; [lia | reflexivity].
    Qed.
