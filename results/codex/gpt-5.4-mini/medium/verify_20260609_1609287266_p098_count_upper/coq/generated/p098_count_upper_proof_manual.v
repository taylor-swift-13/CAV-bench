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
From SimpleC.EE.CAV.verify_20260609_1609287266_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  subst retval.
  change (count_upper_even_upto 0 l) with 0.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hchar : Znth i l 0 = 85).
  { rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H by lia.
    exact H.
  }
  assert (Heven : i % 2 = 0) by assumption.
  assert (Hstep : count + 1 = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index, is_upper_vowel.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Hchar.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hchar : Znth i l 0 = 73).
  { rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H by lia.
    exact H.
  }
  assert (Heven : i % 2 = 0) by assumption.
  assert (Hstep : count + 1 = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index, is_upper_vowel.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Hchar.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hchar : Znth i l 0 = 65).
  { rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H by lia.
    exact H.
  }
  assert (Heven : i % 2 = 0) by assumption.
  assert (Hstep : count + 1 = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index, is_upper_vowel.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Hchar.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hchar : Znth i l 0 = 69).
  { rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H by lia.
    exact H.
  }
  assert (Heven : i % 2 = 0) by assumption.
  assert (Hstep : count + 1 = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index, is_upper_vowel.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Hchar.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hchar : Znth i l 0 = 79).
  { rewrite app_Znth1 in H by lia.
    exact H.
  }
  assert (Heven : i % 2 = 0) by assumption.
  assert (Hstep : count + 1 = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index, is_upper_vowel.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Hchar.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Heven : i % 2 = 0) by assumption.
  assert (Huv : is_upper_vowel (Znth i l 0) = false).
  { unfold is_upper_vowel.
    assert (H85 : Znth i l 0 <> 85).
    { intro Heq. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H by lia. rewrite Heq in H. contradiction. }
    assert (H79 : Znth i l 0 <> 79).
    { intro Heq. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H0 by lia. rewrite Heq in H0. contradiction. }
    assert (H73 : Znth i l 0 <> 73).
    { intro Heq. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H1 by lia. rewrite Heq in H1. contradiction. }
    assert (H69 : Znth i l 0 <> 69).
    { intro Heq. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H2 by lia. rewrite Heq in H2. contradiction. }
    assert (H65 : Znth i l 0 <> 65).
    { intro Heq. rewrite (@app_Znth1 Z 0 l (0 :: nil) i) in H3 by lia. rewrite Heq in H3. contradiction. }
    destruct (Z.eqb (Znth i l 0) 65) eqn:E65; [apply Z.eqb_eq in E65; contradiction|].
    simpl.
    destruct (Z.eqb (Znth i l 0) 69) eqn:E69; [apply Z.eqb_eq in E69; contradiction|].
    simpl.
    destruct (Z.eqb (Znth i l 0) 73) eqn:E73; [apply Z.eqb_eq in E73; contradiction|].
    simpl.
    destruct (Z.eqb (Znth i l 0) 79) eqn:E79; [apply Z.eqb_eq in E79; contradiction|].
    simpl.
    destruct (Z.eqb (Znth i l 0) 85) eqn:E85; [apply Z.eqb_eq in E85; contradiction|].
    reflexivity.
  }
  assert (Hstep : count = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    unfold is_even_index.
    replace (Z.rem i 2) with 0 by (symmetry; exact Heven).
    rewrite Huv.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pures.
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hodd : i % 2 <> 0) by assumption.
  assert (Hevenfalse : is_even_index i = false).
  { unfold is_even_index.
    destruct (Z.eqb (Z.rem i 2) 0) eqn:Heq.
    - apply Z.eqb_eq in Heq.
      contradiction.
    - reflexivity.
  }
  assert (Hstep : count = count_upper_even_upto (i + 1) l).
  { rewrite Hc.
    unfold count_upper_even_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hi : Z.of_nat (Z.to_nat i) = i) by (rewrite Z2Nat.id by lia; reflexivity).
    rewrite <- Hi.
    simpl.
    repeat (rewrite Z2Nat.id by lia).
    rewrite Hevenfalse.
    reflexivity.
  }
  rewrite Hstep.
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  assert (Hbound : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  { induction n as [|n IH]; intros l0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l0 0))).
      + specialize (IH l0). lia.
      + specialize (IH l0). lia.
  }
  assert (Hprefix_le_i : count_upper_even_upto i l <= i).
  { unfold count_upper_even_upto.
    pose proof (Hbound (Z.to_nat i) l) as Htmp.
    rewrite Z2Nat.id in Htmp by lia.
    lia.
  }
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hcount_le_i : count <= i).
  { replace count with (count_upper_even_upto i l) by (symmetry; exact Hc).
    exact Hprefix_le_i.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_13 : p098_count_upper_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  assert (Hbound : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  { induction n as [|n IH]; intros l0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l0 0))).
      + specialize (IH l0). lia.
      + specialize (IH l0). lia.
  }
  assert (Hprefix_le_i : count_upper_even_upto i l <= i).
  { unfold count_upper_even_upto.
    pose proof (Hbound (Z.to_nat i) l) as Htmp.
    rewrite Z2Nat.id in Htmp by lia.
    lia.
  }
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hcount_le_i : count <= i).
  { replace count with (count_upper_even_upto i l) by (symmetry; exact Hc).
    exact Hprefix_le_i.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_15 : p098_count_upper_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  assert (Hbound : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  { induction n as [|n IH]; intros l0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l0 0))).
      + specialize (IH l0). lia.
      + specialize (IH l0). lia.
  }
  assert (Hprefix_le_i : count_upper_even_upto i l <= i).
  { unfold count_upper_even_upto.
    pose proof (Hbound (Z.to_nat i) l) as Htmp.
    rewrite Z2Nat.id in Htmp by lia.
    lia.
  }
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hcount_le_i : count <= i).
  { replace count with (count_upper_even_upto i l) by (symmetry; exact Hc).
    exact Hprefix_le_i.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_17 : p098_count_upper_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  assert (Hbound : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  { induction n as [|n IH]; intros l0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l0 0))).
      + specialize (IH l0). lia.
      + specialize (IH l0). lia.
  }
  assert (Hprefix_le_i : count_upper_even_upto i l <= i).
  { unfold count_upper_even_upto.
    pose proof (Hbound (Z.to_nat i) l) as Htmp.
    rewrite Z2Nat.id in Htmp by lia.
    lia.
  }
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hcount_le_i : count <= i).
  { replace count with (count_upper_even_upto i l) by (symmetry; exact Hc).
    exact Hprefix_le_i.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
  entailer!.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_19 : p098_count_upper_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  assert (Hbound : forall n l0, count_upper_even_upto_nat n l0 <= Z.of_nat n).
  { induction n as [|n IH]; intros l0; simpl.
    - lia.
    - destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l0 0))).
      + specialize (IH l0). lia.
      + specialize (IH l0). lia.
  }
  assert (Hprefix_le_i : count_upper_even_upto i l <= i).
  { unfold count_upper_even_upto.
    pose proof (Hbound (Z.to_nat i) l) as Htmp.
    rewrite Z2Nat.id in Htmp by lia.
    lia.
  }
  assert (Hc : count = count_upper_even_upto i l) by assumption.
  assert (Hcount_le_i : count <= i).
  { replace count with (count_upper_even_upto i l) by (symmetry; exact Hc).
    exact Hprefix_le_i.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  entailer!.
  entailer!.
Qed.
