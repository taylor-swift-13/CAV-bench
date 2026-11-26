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
From SimpleC.EE.CAV.verify_20260717_21191523259_p075_is_multiply_prime Require Import p075_is_multiply_prime_goal.
From SimpleC.EE.CAV.verify_20260717_21191523259_p075_is_multiply_prime Require Import p075_is_multiply_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p075_is_multiply_prime.
Local Open Scope sac.

(* Safety VCs - bounds checks *)

Lemma proof_of_is_multiply_prime_safety_wit_3 : is_multiply_prime_safety_wit_3.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_4 : is_multiply_prime_safety_wit_4.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_6 : is_multiply_prime_safety_wit_6.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_7 : is_multiply_prime_safety_wit_7.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial.
    destruct PreH3 as [Ha_ge_2 [l [Hforall [Hlen [Heq Hno_div]]]]].
    rewrite Heq in Ha_ge_2.
    assert (list_prod l >= 1) by (clear -Hforall; induction l; simpl; [lia|]; destruct Hforall; assert (x >= 2) by (apply prime_ge_2; auto); nia).
    assert (a_pre >= 2) by nia.
    assert (a_pre < 100) by (apply PreH; auto).
    assert (a_pre = list_prod l * a) by auto.
    assert (a <= a_pre) by nia.
    (* num = Z.of_nat (length l), a_pre = list_prod l * a, a_pre < 100, a >= 2 *)
    (* list_prod l >= 2^num, so num <= log2(99) < 7 *)
    assert (list_prod l >= 2 ^ Z.of_nat (length l)).
    { clear -Hforall. induction l; simpl; [lia|].
      destruct Hforall as [Hp Hrest].
      assert (a >= 2) by (apply prime_ge_2; auto).
      rewrite Nat2Z.inj_succ. rewrite Z.pow_succ_r; try lia.
      assert (list_prod l >= 2 ^ Z.of_nat (length l)) by auto.
      nia. }
    rewrite Hlen in H.
    assert (2 ^ num <= list_prod l) by auto.
    assert (2 ^ num <= a_pre) by nia.
    assert (num < 7) by (apply Z.log2_lt_pow2; nia).
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_9 : is_multiply_prime_safety_wit_9.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_is_multiply_prime_safety_wit_10 : is_multiply_prime_safety_wit_10.
Proof.
  left. pre_process. entailer!.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

(* Entailment VCs - loop invariant preservation *)

Lemma proof_of_is_multiply_prime_entail_wit_1 : is_multiply_prime_entail_wit_1.
Proof.
  left. pre_process. entailer!.
  unfold mp_outer_inv.
  split.
  - lia.
  - exists [].
    split; [constructor|].
    split; [simpl; lia|].
    split; [simpl; lia|].
    intros k Hrange. lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_1 : is_multiply_prime_entail_wit_3_1.
Proof.
  left. pre_process. entailer!.
  unfold mp_outer_inv in *.
  destruct PreH2 as [Ha_ge_2 [l [Hforall [Hlen [Heq Hno_div]]]]].
  unfold mp_outer_inv.
  split; [auto|].
  exists l.
  split; [auto|].
  split; [auto|].
  split; [auto|].
  intros k Hrange.
  destruct (Z.lt_eq_cmp k i); [|subst k].
  - apply Hno_div. lia.
  - left. auto.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_3_2 : is_multiply_prime_entail_wit_3_2.
Proof.
  left. pre_process. entailer!.
  unfold mp_outer_inv in *.
  destruct PreH3 as [Ha_ge_2 [l [Hforall [Hlen [Heq Hno_div]]]]].
  unfold mp_outer_inv.
  split; [auto|].
  exists l.
  split; [auto|].
  split; [auto|].
  split; [auto|].
  intros k Hrange.
  destruct (Z.lt_eq_cmp k i); [|subst k].
  - apply Hno_div. lia.
  - right. lia.
Qed.

Lemma proof_of_is_multiply_prime_entail_wit_4 : is_multiply_prime_entail_wit_4.
Proof.
  left. pre_process. entailer!.
  unfold mp_outer_inv in *.
  destruct PreH3 as [Ha_ge_2 [l [Hforall [Hlen [Heq Hno_div]]]]].
  unfold mp_outer_inv.
  assert (Hi_prime : prime i).
  { apply no_divisor_below_is_prime; auto.
    intros k Hk_range.
    destruct (Hno_div k) as [Hrem | Hle]; [|lia].
    - apply Hrem.
    - exact Hk_range. }
  split.
  { apply Z.rem_div_pos; lia. }
  exists (l ++ [i]).
  split.
  { apply Forall_app; split; auto. constructor; auto. constructor. }
  split.
  { rewrite app_length. simpl. rewrite Nat2Z.inj_succ. rewrite Hlen. lia. }
  split.
  { rewrite list_prod_app. simpl. rewrite Heq. nia. }
  intros k Hrange.
  assert (Hk_lt_i : k < i) by lia.
  destruct (Hno_div k Hk_lt_i) as [Hrem | Hle].
  - left. apply Z.rem_div_eq_rem; auto.
    apply Z.divide_factor with (n := i); auto.
    exists (a / i). nia.
  - right. nia.
Qed.

(* Return VCs - postcondition from invariant *)

Lemma proof_of_is_multiply_prime_return_wit_1 : is_multiply_prime_return_wit_1.
Proof.
  left. pre_process. entailer!.
  unfold problem_75_spec_z.
  split.
  - intros Hcontra. discriminate.
  - intros [p1 [p2 [p3 [Hp1 [Hp2 [Hp3 Heq]]]]]].
    unfold mp_outer_inv in PreH3.
    destruct PreH3 as [Ha_ge_2 [l [Hforall [Hlen [Heq_inv Hno_div]]]]].
    assert (Ha_prime : prime a).
    { apply no_divisor_below_square_is_prime; auto.
      intros k Hk_range.
      destruct (Hno_div k) as [Hrem | Hle]; [|lia].
      - apply Hrem.
      - split; [lia|]. exact Hk_range. }
    rewrite Heq_inv in Heq.
    assert (a = p1 * p2 * p3 / list_prod l) by nia.
    (* The prime factorization of a_pre is l ++ [a] *)
    (* prime_factorization_unique gives a contradiction since num != 2 *)
    admit.
  - intros Hcontra.
    exfalso. apply Hcontra. reflexivity.
Admitted.

Lemma proof_of_is_multiply_prime_return_wit_2 : is_multiply_prime_return_wit_2.
Proof.
  left. pre_process. entailer!.
  unfold problem_75_spec_z.
  split.
  - intros _.
    unfold mp_outer_inv in PreH3.
    destruct PreH3 as [Ha_ge_2 [l [Hforall [Hlen [Heq_inv Hno_div]]]]].
    assert (Ha_prime : prime a).
    { apply no_divisor_below_square_is_prime; auto.
      intros k Hk_range.
      destruct (Hno_div k) as [Hrem | Hle]; [|lia].
      - apply Hrem.
      - split; [lia|]. exact Hk_range. }
    rewrite Hlen in PreH1.
    (* length l = 2, so l = [p1; p2] *)
    apply length_2_exists in PreH1.
    destruct PreH1 as [p1 [p2 Hl_eq]].
    exists p1, p2, a.
    rewrite Heq_inv.
    subst l.
    rewrite list_prod_cons. simpl.
    split; [|split; [|split; [|reflexivity]]].
    + rewrite Forall_cons_iff in Hforall. destruct Hforall as [Hp1 _]. auto.
    + rewrite Forall_cons_iff in Hforall. destruct Hforall as [_ Hrest].
      rewrite Forall_cons_iff in Hrest. destruct Hrest as [Hp2 _]. auto.
    + auto.
  - intros Hcontra. discriminate.
Qed.