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
From SimpleC.EE.CAV.verify_20260614_00280225644_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_safety_wit_13 : p064_vowels_count_safety_wit_13.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures.
  - 
    dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_15 : p064_vowels_count_safety_wit_15.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_17 : p064_vowels_count_safety_wit_17.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_19 : p064_vowels_count_safety_wit_19.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_21 : p064_vowels_count_safety_wit_21.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_23 : p064_vowels_count_safety_wit_23.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_25 : p064_vowels_count_safety_wit_25.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_27 : p064_vowels_count_safety_wit_27.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_29 : p064_vowels_count_safety_wit_29.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_31 : p064_vowels_count_safety_wit_31.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_51 : p064_vowels_count_safety_wit_51.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_safety_wit_53 : p064_vowels_count_safety_wit_53.
Proof.
  pre_process.
  assert (Hcnt_nonneg : 0 <= p064_vowels_count.count_regular_vowels_upto i l).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    clear Hxs.
    induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
    - lia.
    - destruct (p064_vowels_count.is_regular_vowel a); lia.
  }
  assert (Hcnt_le_i : p064_vowels_count.count_regular_vowels_upto i l <= i).
  {
    unfold p064_vowels_count.count_regular_vowels_upto.
    remember (firstn (Z.to_nat i) l) as xs eqn:Hxs.
    assert (Hxs_bound :
      p064_vowels_count.count_regular_vowels_list xs <= Zlength xs).
    {
      clear Hxs.
      induction xs as [|a xs IH]; cbn [p064_vowels_count.count_regular_vowels_list].
      - rewrite Zlength_nil; lia.
      - rewrite Zlength_cons.
        destruct (p064_vowels_count.is_regular_vowel a); lia.
    }
    assert (Hlen_bound : Zlength xs <= i).
    {
      subst xs.
      rewrite Zlength_correct.
      replace i with (Z.of_nat (Z.to_nat i)) by (rewrite Z2Nat.id; lia).
      apply Nat2Z.inj_le.
      rewrite length_firstn.
      lia.
    }
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - subst retval.
    cancel.
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial.
      unfold p064_vowels_count.count_regular_vowels_upto.
      simpl.
      reflexivity.
Qed.
