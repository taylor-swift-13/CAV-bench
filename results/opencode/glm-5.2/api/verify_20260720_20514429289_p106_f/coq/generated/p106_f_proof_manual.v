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
From SimpleC.EE.CAV.verify_20260720_20514429289_p106_f Require Import p106_f_goal.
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
  assert (Hge0: 0 <= i) by (match goal with H: 0 <= i |- _ => exact H end).
  assert (Htri: triangular (i + 1) = triangular i + (i + 1)).
  { unfold triangular, triangular_fuel.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [triangular_fuel].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  split_pures.
  - dump_pre_spatial.
    match goal with H: ?x = triangular i |- _ => rewrite H end.
    rewrite <- Htri.
    match goal with H: f_seq_int_range n0 |- _ => apply H end.
    lia.
  - dump_pre_spatial.
    match goal with H: ?x = triangular i |- _ => rewrite H end.
    rewrite <- Htri.
    match goal with H: f_seq_int_range n0 |- _ => apply H end.
    lia.
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  assert (Hge0: 0 <= i) by (match goal with H: 0 <= i |- _ => exact H end).
  assert (Hfac: factorial (i + 1) = factorial i * (i + 1)).
  { unfold factorial, factorial_fuel_106.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [factorial_fuel_106].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:E.
    - apply Z.leb_le in E.
      assert (Hi: i = 0) by lia.
      rewrite Hi.
      reflexivity.
    - rewrite Z.mul_comm. reflexivity. }
  split_pures.
  - dump_pre_spatial.
    match goal with H: ?y = factorial i |- _ => rewrite H end.
    rewrite <- Hfac.
    match goal with H: f_seq_int_range n0 |- _ => apply H end.
    lia.
  - dump_pre_spatial.
    match goal with H: ?y = factorial i |- _ => rewrite H end.
    rewrite <- Hfac.
    match goal with H: f_seq_int_range n0 |- _ => apply H end.
    lia.
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  assert (Hnp: n_pre = n0) by (match goal with H: n_pre = n0 |- _ => exact H end).
  subst n_pre.
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel ((( &( "n" ) )) # Int  |-> n0).
  - split_pures; dump_pre_spatial; first
      [ lia
      | assumption
      | (unfold triangular, triangular_fuel; reflexivity)
      | (unfold factorial, factorial_fuel_106; reflexivity)
      | (rewrite Zlength_nil; reflexivity)
      | (change (sublist 0 0 (f_seq n0)) with (@nil Z); reflexivity) ].
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  Exists (l_2 ++ (p * (i + 1)) :: nil).
  assert (Hge0: 0 <= i) by (match goal with H: 0 <= i |- _ => exact H end).
  assert (Htri: triangular (i + 1) = triangular i + (i + 1)).
  { unfold triangular, triangular_fuel.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [triangular_fuel].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  assert (Hfac: factorial (i + 1) = factorial i * (i + 1)).
  { unfold factorial, factorial_fuel_106.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [factorial_fuel_106].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:E.
    - apply Z.leb_le in E.
      assert (Hi: i = 0) by lia.
      rewrite Hi.
      reflexivity.
    - rewrite Z.mul_comm. reflexivity. }
  assert (Heven: Z.even (i + 1) = true).
  { assert (Hrem: Z.rem (i + 1) 2 = 0) by (match goal with H: Z.rem (i + 1) 2 = 0 |- _ => exact H end).
    assert (H2neq0: 2 <> 0) by lia.
    apply (proj1 (Z.rem_mod_eq_0 (i + 1) 2 H2neq0)) in Hrem.
    rewrite Zmod_even in Hrem.
    destruct (Z.even (i + 1)); [ reflexivity | discriminate Hrem ]. }
  assert (Hfelem: f_elem (i + 1) = factorial (i + 1)).
  { unfold f_elem. rewrite Heven. reflexivity. }
  assert (HZnth_nth: forall (A: Type) (l: list A) (i0: Z) (d: A),
    0 <= i0 -> Znth i0 l d = List.nth (Z.to_nat i0) l d).
  { intros A l0. induction l0; intros i0 d0 Hi0.
    - reflexivity.
    - destruct (Z.eq_dec i0 0) as [Hiz | Hinz].
      + subst i0. simpl. reflexivity.
      + assert (Hpos0: i0 > 0) by lia.
        rewrite Znth_cons by exact Hpos0.
        assert (Hnat0: Z.to_nat i0 = S (Z.to_nat (i0 - 1))).
        { rewrite <- Z2Nat.inj_succ by lia. f_equal. lia. }
        rewrite Hnat0. simpl. apply IHl0. lia. }
  assert (Hnth: Znth i (f_seq n0) 0 = f_elem (i + 1)).
  { assert (Hin: i < n0) by (match goal with H: i < n0 |- _ => exact H end).
    unfold f_seq.
    rewrite (HZnth_nth _ _ i 0) by exact Hge0.
    assert (Hindep: List.nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0))) 0 =
                List.nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0))) (f_elem (0 + 1))).
    { apply nth_indep. rewrite length_map. rewrite Zseq_length. lia. }
    rewrite Hindep.
    change (f_elem (0 + 1)) with ((fun (j : Z) => f_elem (j + 1)) 0).
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by exact Hge0.
    reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (l_2 ++ (p * (i + 1)) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
  - split_pures; dump_pre_spatial.
    all: try lia.
    all: try assumption.
    all: try reflexivity.
    all: try (match goal with H: ?x = triangular i |- _ => rewrite H end; rewrite <- Htri; reflexivity).
    all: try (match goal with H: ?y = factorial i |- _ => rewrite H end; rewrite <- Hfac; reflexivity).
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; match goal with H: Zlength l_2 = i |- _ => rewrite H end; rewrite Z.add_0_r; reflexivity).
    all: try (match goal with H: ?y = factorial i |- _ => rewrite H end; rewrite <- Hfac; rewrite <- Hfelem; rewrite <- Hnth;
         match goal with H: l_2 = sublist 0 i (f_seq n0) |- _ => rewrite H end;
         rewrite (sublist_split 0 (i + 1) i (f_seq n0));
         [ rewrite (sublist_single 0 i (f_seq n0));
           [ reflexivity
           | assert (Hlen: Zlength (f_seq n0) = n0) by (unfold f_seq; rewrite length_map, Zseq_length; rewrite Z2Nat.id by lia; reflexivity);
             split; [ match goal with H: 0 <= i |- _ => exact H end | rewrite Hlen; match goal with H: i < n0 |- _ => exact H end ] ]
         | split; [ match goal with H: 0 <= i |- _ => exact H end | rewrite Z.add_1_r; apply Z.le_le_succ_r ] ]).
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  Exists (l_2 ++ (s + (i + 1)) :: nil).
  assert (Hge0: 0 <= i) by (match goal with H: 0 <= i |- _ => exact H end).
  assert (Htri: triangular (i + 1) = triangular i + (i + 1)).
  { unfold triangular, triangular_fuel.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [triangular_fuel].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:E.
    - apply Z.leb_le in E. lia.
    - reflexivity. }
  assert (Hfac: factorial (i + 1) = factorial i * (i + 1)).
  { unfold factorial, factorial_fuel_106.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    cbn [factorial_fuel_106].
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:E.
    - apply Z.leb_le in E.
      assert (Hi: i = 0) by lia.
      rewrite Hi.
      reflexivity.
    - rewrite Z.mul_comm. reflexivity. }
  assert (Hodd: Z.even (i + 1) = false).
  { assert (Hrem: Z.rem (i + 1) 2 <> 0) by (match goal with H: Z.rem (i + 1) 2 <> 0 |- _ => exact H end).
    assert (H2neq0: 2 <> 0) by lia.
    assert (Hmod: Z.modulo (i + 1) 2 <> 0).
    { intro Hc. apply Hrem. apply (proj2 (Z.rem_mod_eq_0 (i + 1) 2 H2neq0)). exact Hc. }
    destruct (Z.even (i + 1)) eqn:Heven2.
    - exfalso. apply Hmod.
      assert (Hzeq: Z.modulo (i + 1) 2 = if Z.even (i + 1) then 0%Z else 1%Z) by exact (Zmod_even (i + 1)).
      rewrite Heven2 in Hzeq. exact Hzeq.
    - reflexivity. }
  assert (Hfelem: f_elem (i + 1) = triangular (i + 1)).
  { unfold f_elem. rewrite Hodd. reflexivity. }
  assert (HZnth_nth: forall (A: Type) (l: list A) (i0: Z) (d: A),
    0 <= i0 -> Znth i0 l d = List.nth (Z.to_nat i0) l d).
  { intros A l0. induction l0; intros i0 d0 Hi0.
    - reflexivity.
    - destruct (Z.eq_dec i0 0) as [Hiz | Hinz].
      + subst i0. simpl. reflexivity.
      + assert (Hpos0: i0 > 0) by lia.
        rewrite Znth_cons by exact Hpos0.
        assert (Hnat0: Z.to_nat i0 = S (Z.to_nat (i0 - 1))).
        { rewrite <- Z2Nat.inj_succ by lia. f_equal. lia. }
        rewrite Hnat0. simpl. apply IHl0. lia. }
  assert (Hnth: Znth i (f_seq n0) 0 = f_elem (i + 1)).
  { assert (Hin: i < n0) by (match goal with H: i < n0 |- _ => exact H end).
    unfold f_seq.
    rewrite (HZnth_nth _ _ i 0) by exact Hge0.
    assert (Hindep: List.nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0))) 0 =
                List.nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0))) (f_elem (0 + 1))).
    { apply nth_indep. rewrite length_map. rewrite Zseq_length. lia. }
    rewrite Hindep.
    change (f_elem (0 + 1)) with ((fun (j : Z) => f_elem (j + 1)) 0).
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by exact Hge0.
    reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (l_2 ++ (s + (i + 1)) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
  - split_pures; dump_pre_spatial.
    all: try lia.
    all: try assumption.
    all: try reflexivity.
    all: try (match goal with H: ?x = triangular i |- _ => rewrite H end; rewrite <- Htri; reflexivity).
    all: try (match goal with H: ?y = factorial i |- _ => rewrite H end; rewrite <- Hfac; reflexivity).
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; match goal with H: Zlength l_2 = i |- _ => rewrite H end; rewrite Z.add_0_r; reflexivity).
    all: try (match goal with H: ?x = triangular i |- _ => rewrite H end; rewrite <- Htri; rewrite <- Hfelem; rewrite <- Hnth;
         match goal with H: l_2 = sublist 0 i (f_seq n0) |- _ => rewrite H end;
         rewrite (sublist_split 0 (i + 1) i (f_seq n0));
         [ rewrite (sublist_single 0 i (f_seq n0));
           [ reflexivity
           | assert (Hlen: Zlength (f_seq n0) = n0) by (unfold f_seq; rewrite length_map, Zseq_length; rewrite Z2Nat.id by lia; reflexivity);
             split; [ match goal with H: 0 <= i |- _ => exact H end | rewrite Hlen; match goal with H: i < n0 |- _ => exact H end ] ]
         | split; [ match goal with H: 0 <= i |- _ => exact H end | rewrite Z.add_1_r; apply Z.le_le_succ_r ] ]).
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  Exists (f_seq n0) n0 data_2.
  assert (Hi: i = n0) by (match goal with H: i >= n0 |- _ => lia end).
  subst i.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n0 l).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n0 - 0) with n0 by lia.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel (IntArray.full data_2 n0 l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. unfold problem_106_spec. lia.
    + dump_pre_spatial.
      assert (Hlen: Zlength (f_seq n0) = n0).
      { unfold f_seq. rewrite length_map. rewrite Zseq_length. rewrite Z2Nat.id by lia. reflexivity. }
      rewrite Hlen.
      rewrite (sublist_self (f_seq n0) n0) by exact Hlen.
      reflexivity.
Qed.
