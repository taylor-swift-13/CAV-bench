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
From SimpleC.EE.CAV.verify_20260623_13232627494_p065_circular_shift Require Import p065_circular_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import base_conversion_lib.
Require Import p065_circular_shift.
Local Open Scope sac.

(* ========================================================================== *)
(* Helper lemmas about base_digits / decimal_digits                          *)
(* ========================================================================== *)

Lemma base_digits_pos_zero : base_digits_pos 0 10 = nil.
Proof. unfold base_digits_pos. simpl. reflexivity. Qed.

Lemma Zlength_base_digits_pos_zero : Zlength (base_digits_pos 0 10) = 0.
Proof. rewrite base_digits_pos_zero. reflexivity. Qed.

Lemma base_digits_zero : base_digits 0 10 = cons 48 nil.
Proof. rewrite base_digits_equation. destruct (Z.leb_spec 10 1); try lia. destruct (Z.leb_spec 0 0); try lia. reflexivity. Qed.

Lemma base_digits_small : forall n, 0 < n < 10 -> base_digits n 10 = cons (48 + n) nil.
Proof.
  intros n [H1 H2]. rewrite base_digits_equation.
  destruct (Z.leb_spec 10 1); try lia. destruct (Z.leb_spec n 0); try lia.
  destruct (Z.ltb_spec n 10); try lia. reflexivity.
Qed.

Lemma base_digits_step : forall n, 10 <= n ->
  base_digits n 10 = (base_digits (n / 10) 10 ++ cons (48 + (n mod 10)) nil)%list.
Proof.
  intros n Hge. rewrite base_digits_equation at 1.
  destruct (Z.leb_spec 10 1); try lia. destruct (Z.leb_spec n 0); try lia.
  destruct (Z.ltb_spec n 10); try lia. reflexivity.
Qed.

Lemma base_digits_pos_pos : forall n, 0 < n -> base_digits_pos n 10 = base_digits n 10.
Proof. intros. unfold base_digits_pos. destruct (Z.leb_spec n 0); try lia. reflexivity. Qed.

Lemma base_digits_pos_pos_zlength : forall n, 0 < n -> 1 <= Zlength (base_digits_pos n 10).
Proof.
  intros n Hpos. rewrite base_digits_pos_pos by lia.
  destruct (Z.lt_ge_cases n 10).
  - rewrite base_digits_small by lia. cbn. lia.
  - rewrite base_digits_step by lia.
    rewrite Zlength_app. replace (Zlength (cons (48 + n mod 10) nil)) with 1 by reflexivity.
    pose proof (Zlength_nonneg (base_digits (n / 10) 10)). lia.
Qed.

Lemma base_digits_pos_step_zlength : forall n, 0 < n ->
  Zlength (base_digits_pos n 10) = Zlength (base_digits_pos (n / 10) 10) + 1.
Proof.
  intros n Hpos. destruct (Z.lt_ge_cases n 10).
  - assert (n / 10 = 0) by (apply Z.div_small; lia).
    rewrite H0, Zlength_base_digits_pos_zero.
    rewrite base_digits_pos_pos by lia. rewrite base_digits_small by lia. cbn. lia.
  - rewrite base_digits_pos_pos by lia. rewrite base_digits_step by lia.
    rewrite Zlength_app. assert (0 < n / 10) by (apply Z.div_str_pos; lia).
    rewrite base_digits_pos_pos by lia.
    replace (Zlength (cons (48 + n mod 10) nil)) with 1 by reflexivity. lia.
Qed.

Lemma base_digits_pos_last_digit : forall tmp, 0 < tmp ->
  Znth (Zlength (base_digits_pos tmp 10) - 1) (base_digits_pos tmp 10) 0 = 48 + tmp mod 10.
Proof.
  intros tmp Hpos. rewrite base_digits_pos_pos by lia.
  destruct (Z.lt_ge_cases tmp 10).
  - rewrite base_digits_small by lia. cbn.
    assert (tmp mod 10 = tmp) by (apply Z.mod_small; lia). rewrite H0. reflexivity.
  - rewrite base_digits_step by lia.
    rewrite Zlength_app.
    replace (Zlength (cons (48 + tmp mod 10) nil)) with 1 by reflexivity.
    rewrite app_Znth2.
    + replace (Zlength (base_digits (tmp / 10) 10) + 1 - 1 - Zlength (base_digits (tmp / 10) 10)) with 0 by lia.
      unfold Znth. simpl. reflexivity.
    + pose proof (Zlength_nonneg (base_digits (tmp / 10) 10)). lia.
Qed.

Lemma decimal_digits_eq_base_digits : forall n, 0 <= n -> decimal_digits n = base_digits n 10.
Proof.
  intros n Hn. unfold decimal_digits.
  remember (Z.to_nat n) as m. assert (n = Z.of_nat m) by lia. subst n. clear Heqm Hn.
  induction m using lt_wf_ind. unfold to_digits.
  destruct (Nat.eqb_spec m 0).
  - subst. simpl. rewrite base_digits_zero. reflexivity.
  - assert (Hm : (0 < m)%nat) by lia.
    assert (Hfuel: forall fuel k, (k <= fuel)%nat -> (0 < k)%nat ->
      map (fun d => 48 + Z.of_nat d) (to_digits_fuel k fuel) = base_digits (Z.of_nat k) 10).
    {
      clear H Hm n. intros fuel. induction fuel as [|fuel IHfuel].
      - intros. lia.
      - intros k Hfuel Hmpos. unfold to_digits_fuel; fold to_digits_fuel.
        destruct (Nat.ltb_spec k 10).
        + replace ((k <? 10)%nat) with true.
          2: { symmetry. apply Nat.ltb_lt. lia. }
          simpl map. rewrite base_digits_small. 2: { split. lia. lia. } reflexivity.
        + assert (Hkd : ((k / 10)%nat <= fuel)%nat).
          { assert ((k / 10)%nat < k)%nat by (apply Nat.div_lt; lia). lia. }
          assert (Hkdp : (0 < (k / 10)%nat)%nat) by (apply Nat.div_str_pos; lia).
          replace ((k <? 10)%nat) with false.
          2: { symmetry. apply Nat.ltb_ge. lia. }
          rewrite map_app.
          rewrite (IHfuel ((k / 10)%nat) Hkd Hkdp).
          assert (Hk10 : 10 <= Z.of_nat k) by lia.
          rewrite (base_digits_step _ Hk10). simpl map.
          assert (Hdiv : Z.of_nat k / 10 = Z.of_nat (k / 10)%nat).
          { rewrite Nat2Z.inj_div. reflexivity. }
          rewrite Hdiv.
          assert (Hmod : Z.of_nat k mod 10 = Z.of_nat (k mod 10)%nat).
          { rewrite Nat2Z.inj_mod. reflexivity. }
          rewrite Hmod. reflexivity.
    }
    apply Hfuel; lia.
Qed.

Lemma decimal_digits_zero : decimal_digits 0 = cons 48 nil.
Proof. rewrite decimal_digits_eq_base_digits by lia. apply base_digits_zero. Qed.
Lemma Zlength_decimal_digits_zero : Zlength (decimal_digits 0) = 1.
Proof. rewrite decimal_digits_zero. reflexivity. Qed.

Lemma decimal_digits_eq_base_digits_pos : forall n, 0 < n -> decimal_digits n = base_digits_pos n 10.
Proof. intros. rewrite decimal_digits_eq_base_digits by lia. rewrite base_digits_pos_pos by lia. reflexivity. Qed.

Lemma sublist_n_n : forall {A: Type} n (l : list A), sublist n n l = nil.
Proof.
  intros A n l. unfold sublist. apply skipn_all2.
  destruct (Z_le_dec 0 n).
  - rewrite length_firstn. lia.
  - replace (Z.to_nat n) with 0%nat by lia. simpl. lia.
Qed.

(* ========================================================================== *)
(* Verification obligations                                                   *)
(* ========================================================================== *)

Lemma proof_of_p065_circular_shift_safety_wit_23 : p065_circular_shift_safety_wit_23.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_partial_solve_wit_6_pure : p065_circular_shift_partial_solve_wit_6_pure.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_1 : p065_circular_shift_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_2 : p065_circular_shift_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_3 : p065_circular_shift_entail_wit_3.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_4 : p065_circular_shift_entail_wit_4.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_5 : p065_circular_shift_entail_wit_5.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_6 : p065_circular_shift_entail_wit_6.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_7_1 : p065_circular_shift_entail_wit_7_1.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_7_2 : p065_circular_shift_entail_wit_7_2.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_8 : p065_circular_shift_entail_wit_8.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_9 : p065_circular_shift_entail_wit_9.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_10 : p065_circular_shift_entail_wit_10.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_11_1 : p065_circular_shift_entail_wit_11_1.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_entail_wit_11_2 : p065_circular_shift_entail_wit_11_2.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
Proof. Admitted.

Lemma proof_of_p065_circular_shift_return_wit_2 : p065_circular_shift_return_wit_2.
Proof. Admitted.
