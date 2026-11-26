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
Load "examples/CAV/verify_20260628_074555v_p078_hex_key/p078_hex_key_goal.v".
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p078_hex_key_safety_wit_9 : p078_hex_key_safety_wit_9.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_11 : p078_hex_key_safety_wit_11.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_13 : p078_hex_key_safety_wit_13.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_15 : p078_hex_key_safety_wit_15.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_17 : p078_hex_key_safety_wit_17.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
      destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_safety_wit_19 : p078_hex_key_safety_wit_19.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  assert (Hbound_nat: forall prefix : list Z,
      0 <= count_prime_hex_digits prefix <= Z.of_nat (length prefix)).
  {
    intro prefix.
    induction prefix as [|a prefix IH]; simpl.
    - lia.
    - destruct IH as [IHlo IHhi].
    destruct (is_prime_hex_digit a); lia.
  }
  assert (Hbound: 0 <= count_prime_hex_digits (sublist 0 i l) <= Zlength (sublist 0 i l)).
  { specialize (Hbound_nat (sublist 0 i l)). rewrite Zlength_correct. exact Hbound_nat. }
  split_pures.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
  - dump_pre_spatial. subst out. rewrite Zlength_sublist0 in Hbound by lia. lia.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_1 : p078_hex_key_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_1 : p078_hex_key_entail_wit_2_1.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_2 : p078_hex_key_entail_wit_2_2.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_3 : p078_hex_key_entail_wit_2_3.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_4 : p078_hex_key_entail_wit_2_4.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_5 : p078_hex_key_entail_wit_2_5.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_6 : p078_hex_key_entail_wit_2_6.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite app_Znth1 in H by lia.
      rewrite H.
      vm_compute.
      reflexivity.
Qed.

Lemma proof_of_p078_hex_key_entail_wit_2_7 : p078_hex_key_entail_wit_2_7.
Proof.
  pre_process.
  subst out.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l : Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Happ: forall xs x,
          count_prime_hex_digits (xs ++ x :: nil) =
          count_prime_hex_digits xs + (if is_prime_hex_digit x then 1 else 0)).
      {
        intros xs x.
        induction xs as [|a xs IH]; simpl.
        - lia.
        - rewrite IH. lia.
      }
      assert (Hprime_false:
          is_prime_hex_digit (Znth i l 0) = false).
      {
        rewrite app_Znth1 in H by (rewrite Hlen_l; lia).
        rewrite app_Znth1 in H0 by (rewrite Hlen_l; lia).
        rewrite app_Znth1 in H1 by (rewrite Hlen_l; lia).
        rewrite app_Znth1 in H2 by (rewrite Hlen_l; lia).
        rewrite app_Znth1 in H3 by (rewrite Hlen_l; lia).
        rewrite app_Znth1 in H4 by (rewrite Hlen_l; lia).
        apply Z.eqb_neq in H.
        apply Z.eqb_neq in H0.
        apply Z.eqb_neq in H1.
        apply Z.eqb_neq in H2.
        apply Z.eqb_neq in H3.
        apply Z.eqb_neq in H4.
        unfold is_prime_hex_digit.
        rewrite H, H0, H1, H2, H3, H4.
        reflexivity.
      }
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      rewrite Happ.
      rewrite Hprime_false.
      simpl.
      lia.
Qed.

Lemma proof_of_p078_hex_key_return_wit_1 : p078_hex_key_return_wit_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (Hlen_l: Zlength l = m).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    simpl in Hlen.
    lia.
  }
  split_pures.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    subst out.
    assert (i = m) by lia.
    subst i.
    rewrite (sublist_self l m) by exact (eq_sym Hlen_l).
    reflexivity.
Qed.
