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
From SimpleC.EE.CAV.verify_20260706_215907v_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260706_215907v_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_p036_fizz_buzz_safety_wit_26 : p036_fizz_buzz_safety_wit_26.
Proof.
  left.
  pre_process_default; entailer!.
  assert (forall fuel x, 0 <= count_sevens_in_digits_fuel fuel x) as Hfuel_nonneg.
  {
    induction fuel; intros x; simpl.
    - lia.
    - destruct (Z.leb x 0); simpl; try lia.
      specialize (IHfuel (x ÷ 10)).
      destruct (Z.eqb (x mod 10) 7); nia.
  }
  assert (1 <= count_sevens_in_digits q) as Hsev.
  {
    unfold count_sevens_in_digits.
    rewrite Z.max_r by lia.
    assert (0 < Z.to_nat q)%nat as Hnat_pos.
    { apply (proj1 (Z2Nat.inj_lt 0 q ltac:(lia) ltac:(lia))); lia. }
    destruct (Z.to_nat q) eqn:Hnat.
    - lia.
    - simpl.
      destruct (Z.leb q 0) eqn:Hqle.
      + apply Z.leb_le in Hqle; lia.
      + destruct (Z.eqb (q mod 10) 7) eqn:Hmod.
        * apply Z.eqb_eq in Hmod.
          replace (if Z.eqb (q mod 10) 7 then 1 else 0) with 1.
          2:{ rewrite Hmod. reflexivity. }
          pose proof (Hfuel_nonneg n (q ÷ 10)).
          lia.
        * apply Z.eqb_neq in Hmod.
          rewrite PreH1 in Hmod.
          contradiction.
  }
  nia.
Qed.

Lemma proof_of_p036_fizz_buzz_safety_wit_28 : p036_fizz_buzz_safety_wit_28.
Proof.
  left.
  pre_process_default; entailer!.
  assert (forall fuel x, 0 <= count_sevens_in_digits_fuel fuel x) as Hfuel_nonneg.
  {
    induction fuel; intros x; simpl.
    - lia.
    - destruct (Z.leb x 0); simpl; try lia.
      specialize (IHfuel (x ÷ 10)).
      destruct (Z.eqb (x mod 10) 7); nia.
  }
  assert (1 <= count_sevens_in_digits q) as Hsev.
  {
    unfold count_sevens_in_digits.
    rewrite Z.max_r by lia.
    assert (0 < Z.to_nat q)%nat as Hnat_pos.
    { apply (proj1 (Z2Nat.inj_lt 0 q ltac:(lia) ltac:(lia))); lia. }
    destruct (Z.to_nat q) eqn:Hnat.
    - lia.
    - simpl.
      destruct (Z.leb q 0) eqn:Hqle.
      + apply Z.leb_le in Hqle; lia.
      + destruct (Z.eqb (q mod 10) 7) eqn:Hmod.
        * apply Z.eqb_eq in Hmod.
          replace (if Z.eqb (q mod 10) 7 then 1 else 0) with 1.
          2:{ rewrite Hmod. reflexivity. }
          pose proof (Hfuel_nonneg n (q ÷ 10)).
          lia.
        * apply Z.eqb_neq in Hmod.
          rewrite PreH1 in Hmod.
          contradiction.
  }
  nia.
Qed.

Lemma proof_of_p036_fizz_buzz_entail_wit_4_1 : p036_fizz_buzz_entail_wit_4_1.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_entail_wit_4_2 : p036_fizz_buzz_entail_wit_4_2.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_entail_wit_4_3 : p036_fizz_buzz_entail_wit_4_3.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; unfold count_sevens_in_digits; simpl; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_entail_wit_4_4 : p036_fizz_buzz_entail_wit_4_4.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; unfold count_sevens_in_digits; simpl; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_return_wit_1 : p036_fizz_buzz_return_wit_1.
Proof.
  left.
  pre_process_default; entailer!; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_return_wit_2 : p036_fizz_buzz_return_wit_2.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; nia.
Qed.

Lemma proof_of_p036_fizz_buzz_return_wit_3 : p036_fizz_buzz_return_wit_3.
Proof.
  left.
  pre_process_default; entailer!; unfold fizz_buzz_count_36; simpl; nia.
Qed.
