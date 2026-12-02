Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.ground_truth_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

(* BEGIN migrated companion-spec proofs *)
Module MigratedCompanionProofs.
Local Open Scope bool_scope.
Import ListNotations.
Open Scope Z_scope.
Local Open Scope nat_scope.



Lemma count_digit_7_aux_stable : forall k fuel,
  (k <= fuel)%nat ->
  count_digit_7_aux k fuel = count_digit_7 k.
Proof.
  refine (well_founded_induction
            lt_wf
            (fun k => forall fuel, (k <= fuel)%nat -> count_digit_7_aux k fuel = count_digit_7 k)
            _).
  intros k IH fuel Hle.
  destruct k as [| k'].
  - unfold count_digit_7.
    destruct fuel; reflexivity.
  - destruct fuel as [| fuel']; [lia|].
    unfold count_digit_7.
    simpl.
    f_equal.
    specialize (IH (Nat.div (S k') 10)).
    assert (Hdiv : (Nat.div (S k') 10 < S k')%nat).
    { apply Nat.div_lt; lia. }
    specialize (IH Hdiv).
    transitivity (count_digit_7 (Nat.div (S k') 10)).
    + apply IH.
      lia.
    + symmetry.
      apply IH.
      lia.
Qed.

Lemma count_digit_7_step_hit_nat : forall k,
  (0 < k)%nat ->
  (Nat.modulo k 10 = 7)%nat ->
  count_digit_7 k = (1 + count_digit_7 (Nat.div k 10))%nat.
Proof.
  intros [| k] Hpos Hmod; [lia|].
  unfold count_digit_7.
  simpl.
  destruct (Nat.eqb (Nat.modulo (S k) 10) 7) eqn:Htest.
  - apply Nat.eqb_eq in Htest.
    replace
      (if
        match snd (Nat.divmod k 9%nat 0%nat 8%nat) with
        | 0%nat => 9%nat | 1%nat => 8%nat | 2%nat => 7%nat | 3%nat => 6%nat | 4%nat => 5%nat
        | 5%nat => 4%nat | 6%nat => 3%nat | 7%nat => 2%nat | 8%nat => 1%nat
        | S (S (S (S (S (S (S (S (S _)))))))) => 0%nat
        end =? 7%nat
       then 1%nat
       else 0%nat)
      with (if Nat.eqb (Nat.modulo (S k) 10%nat) 7%nat then 1%nat else 0%nat) by reflexivity.
    rewrite Htest.
    simpl.
    replace (count_digit_7_aux (fst (Nat.divmod k 9 0 8)) k)
      with (count_digit_7_aux (Nat.div (S k) 10) k) by reflexivity.
    replace
      (count_digit_7_aux (fst (Nat.divmod k 9 0 8)) (fst (Nat.divmod k 9 0 8)))
      with (count_digit_7_aux (Nat.div (S k) 10) (Nat.div (S k) 10))
      by reflexivity.
    rewrite (count_digit_7_aux_stable (Nat.div (S k) 10) k).
    + reflexivity.
    + apply Nat.lt_succ_r.
      apply Nat.div_lt; lia.
  - apply Nat.eqb_neq in Htest.
    contradiction.
Qed.

Lemma count_digit_7_step_miss_nat : forall k,
  (0 < k)%nat ->
  (Nat.modulo k 10 <> 7)%nat ->
  count_digit_7 k = count_digit_7 (Nat.div k 10).
Proof.
  intros [| k] Hpos Hmod; [lia|].
  unfold count_digit_7.
  simpl.
  destruct (Nat.eqb (Nat.modulo (S k) 10) 7) eqn:Htest.
  - apply Nat.eqb_eq in Htest.
    contradiction.
  - replace
      (if
        match snd (Nat.divmod k 9 0 8) with
        | 0 => 9 | 1 => 8 | 2 => 7 | 3 => 6 | 4 => 5
        | 5 => 4 | 6 => 3 | 7 => 2 | 8 => 1
        | S (S (S (S (S (S (S (S (S _)))))))) => 0
        end =? 7
       then 1
       else 0)
      with (if Nat.eqb (Nat.modulo (S k) 10) 7 then 1 else 0) by reflexivity.
    rewrite Htest.
    simpl.
    replace (count_digit_7_aux (fst (Nat.divmod k 9 0 8)) k)
      with (count_digit_7_aux (Nat.div (S k) 10) k) by reflexivity.
    replace
      (count_digit_7_aux (fst (Nat.divmod k 9 0 8)) (fst (Nat.divmod k 9 0 8)))
      with (count_digit_7_aux (Nat.div (S k) 10) (Nat.div (S k) 10))
      by reflexivity.
    rewrite (count_digit_7_aux_stable (Nat.div (S k) 10) k).
    + reflexivity.
    + apply Nat.lt_succ_r.
      apply Nat.div_lt; lia.
Qed.

Lemma count_digit_7_le_self : forall k,
  (count_digit_7 k <= k)%nat.
Proof.
  refine (well_founded_induction
            lt_wf
            (fun k => (count_digit_7 k <= k)%nat)
            _).
  intros k IH.
  destruct k as [| k].
  - reflexivity.
  - destruct (Nat.eq_dec (Nat.modulo (S k) 10) 7) as [Hhit | Hmiss].
    + rewrite count_digit_7_step_hit_nat by lia.
      assert (Hdivlt : (Nat.div (S k) 10 < S k)%nat).
      { apply Nat.div_lt; lia. }
      specialize (IH (Nat.div (S k) 10) Hdivlt).
      lia.
    + rewrite count_digit_7_step_miss_nat by lia.
      assert (Hdivlt : (Nat.div (S k) 10 < S k)%nat).
      { apply Nat.div_lt; lia. }
      specialize (IH (Nat.div (S k) 10) Hdivlt).
      lia.
Qed.
Local Open Scope Z_scope.


Lemma count_digit7_nonneg : forall q,
  0 <= count_digit7 q.
Proof.
  intro q.
  unfold count_digit7.
  lia.
Qed.

Lemma count_digit7_le_self : forall q,
  0 <= q ->
  count_digit7 q <= q.
Proof.
  intros q Hq.
  unfold count_digit7.
  rewrite <- (Z2Nat.id q) at 2 by lia.
  apply Nat2Z.inj_le.
  apply count_digit_7_le_self.
Qed.

Lemma count_digit7_step_hit : forall q,
  0 < q ->
  q mod 10 = 7 ->
  count_digit7 q = 1 + count_digit7 (q / 10).
Proof.
  intros q Hqpos Hmod.
  unfold count_digit7.
  rewrite Z2Nat.inj_div by lia.
  assert (Hnatmod : (Nat.modulo (Z.to_nat q) 10 = 7)%nat).
  {
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mod.
    rewrite Z2Nat.id by lia.
    exact Hmod.
  }
  rewrite count_digit_7_step_hit_nat.
  2: {
    rewrite <- Z2Nat.inj_0.
    apply Z2Nat.inj_lt; lia.
  }
  2: exact Hnatmod.
  rewrite Nat2Z.inj_add.
  simpl.
  lia.
Qed.

Lemma count_digit7_step_miss : forall q,
  0 < q ->
  q mod 10 <> 7 ->
  count_digit7 q = count_digit7 (q / 10).
Proof.
  intros q Hqpos Hmod.
  unfold count_digit7.
  rewrite Z2Nat.inj_div by lia.
  rewrite count_digit_7_step_miss_nat.
  - reflexivity.
  - rewrite <- Z2Nat.inj_0.
    apply Z2Nat.inj_lt; lia.
  - intro Hnatmod.
    apply Hmod.
    apply (f_equal Z.of_nat) in Hnatmod.
    rewrite Nat2Z.inj_mod in Hnatmod.
    rewrite Z2Nat.id in Hnatmod by lia.
    exact Hnatmod.
Qed.

Lemma fizz_buzz_impl_step_nat : forall n,
  fizz_buzz_impl (S n) =
    (fizz_buzz_impl n +
      (if (Nat.eqb (Nat.modulo n 11) 0) || (Nat.eqb (Nat.modulo n 13) 0)
       then count_digit_7 n
       else 0))%nat.
Proof.
  intro n.
  unfold fizz_buzz_impl.
  rewrite seq_S.
  rewrite fold_left_app.
  simpl.
  lia.
Qed.

Lemma fizzbuzz_upto_0 :
  fizzbuzz_upto 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma fizzbuzz_upto_step_div11 : forall i,
  0 <= i ->
  i mod 11 = 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  unfold fizzbuzz_upto, count_digit7.
  rewrite !Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  rewrite fizz_buzz_impl_step_nat.
  assert (Hmod11 : Nat.eqb (Nat.modulo (Z.to_nat i) 11) 0 = true).
  {
    apply Nat.eqb_eq.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mod.
    rewrite Z2Nat.id by lia.
    exact Hmod.
  }
  rewrite Hmod11.
  simpl.
  lia.
Qed.

Lemma fizzbuzz_upto_step_div13 : forall i,
  0 <= i ->
  i mod 13 = 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  unfold fizzbuzz_upto, count_digit7.
  rewrite !Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  rewrite fizz_buzz_impl_step_nat.
  assert (Hmod13 : Nat.eqb (Nat.modulo (Z.to_nat i) 13) 0 = true).
  {
    apply Nat.eqb_eq.
    apply Nat2Z.inj.
    rewrite Nat2Z.inj_mod.
    rewrite Z2Nat.id by lia.
    exact Hmod.
  }
  rewrite Hmod13.
  destruct (Nat.eqb (Nat.modulo (Z.to_nat i) 11) 0); simpl; lia.
Qed.

Lemma fizzbuzz_upto_step_nondiv : forall i,
  0 <= i ->
  i mod 11 <> 0 ->
  i mod 13 <> 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i.
Proof.
  intros i Hi H11 H13.
  unfold fizzbuzz_upto.
  rewrite !Z2Nat.inj_add by lia.
  simpl.
  rewrite Nat.add_1_r.
  rewrite fizz_buzz_impl_step_nat.
  assert (Hmod11 : Nat.eqb (Nat.modulo (Z.to_nat i) 11) 0 = false).
  {
    apply Nat.eqb_neq.
    intro Hnat.
    apply H11.
    apply (f_equal Z.of_nat) in Hnat.
    rewrite Nat2Z.inj_mod in Hnat.
    rewrite Z2Nat.id in Hnat by lia.
    exact Hnat.
  }
  assert (Hmod13 : Nat.eqb (Nat.modulo (Z.to_nat i) 13) 0 = false).
  {
    apply Nat.eqb_neq.
    intro Hnat.
    apply H13.
    apply (f_equal Z.of_nat) in Hnat.
    rewrite Nat2Z.inj_mod in Hnat.
    rewrite Z2Nat.id in Hnat by lia.
    exact Hnat.
  }
  rewrite Hmod11, Hmod13.
  simpl.
  lia.
Qed.

Lemma fizz_buzz_impl_le_square_nat : forall n,
  (fizz_buzz_impl n <= n * n)%nat.
Proof.
  induction n as [| n IH].
  - reflexivity.
  - rewrite fizz_buzz_impl_step_nat.
    assert (Hdigit : (count_digit_7 n <= n)%nat).
    { apply count_digit_7_le_self. }
    destruct ((Nat.eqb (Nat.modulo n 11) 0) || (Nat.eqb (Nat.modulo n 13) 0)); simpl; lia.
Qed.

Lemma fizzbuzz_upto_le_square : forall i,
  0 <= i ->
  fizzbuzz_upto i <= i * i.
Proof.
  intros i Hi.
  unfold fizzbuzz_upto.
  rewrite <- (Z2Nat.id i) at 2 by lia.
  rewrite <- (Z2Nat.id i) at 3 by lia.
  rewrite <- Nat2Z.inj_mul.
  apply Nat2Z.inj_le.
  apply fizz_buzz_impl_le_square_nat.
Qed.
(* The number of occurrences of 7 at decimal place d below n. *)
Definition sevens_at (n d : Z) : Z :=
  (n / (10*d))*d + Z.min d (Z.max 0 (n mod (10*d) - 7*d)).

Lemma sevens_at_step : forall n d, 0 <= n -> 0 < d ->
  sevens_at (n+1) d = sevens_at n d +
    (if (n/d mod 10 =? 7)%Z then 1 else 0).
Proof.
  intros n d Hn Hd. unfold sevens_at.
  pose (q := n / (10*d)). pose (r := n mod (10*d)).
  assert (E : n = (10*d)*q+r) by (apply Z.div_mod; lia).
  assert (R : 0 <= r < 10*d) by (apply Z.mod_pos_bound; lia).
  assert (digit : n/d mod 10 = r/d).
  { rewrite E at 1. replace ((10*d)*q+r) with (r+(10*q)*d) by ring.
    rewrite Z.div_add by lia. replace (r / d + 10*q) with (r/d+q*10) by ring.
    rewrite Z.mod_add by lia. apply Z.mod_small. split.
    - apply Z.div_pos; lia.
    - apply Z.div_lt_upper_bound; lia. }
  rewrite digit. fold q r.
  destruct (Z.eq_dec (r+1) (10*d)) as [Hend|Hmid].
  - assert (next : n+1 = (q+1)*(10*d)) by nia. rewrite next.
    rewrite Z.div_mul, Z.mod_mul by lia.
    assert (idx : r/d = 9) by (symmetry; apply Z.div_unique with (r:=d-1); [left; lia|nia]).
    rewrite idx. change (9 =? 7)%Z with false. rewrite Z.max_l by lia. rewrite Z.min_r by lia.
    rewrite Z.max_r by lia. rewrite Z.min_l by lia. ring.
  - assert (next : n+1 = r+1 + q*(10*d)) by nia. rewrite next.
    rewrite Z.div_add, Z.mod_add by lia. rewrite Z.div_small, Z.mod_small by lia.
    destruct (r/d =? 7)%Z eqn:D.
    + apply Z.eqb_eq in D. pose proof (Z.div_mod r d ltac:(lia)).
      pose proof (Z.mod_pos_bound r d Hd). rewrite D in *.
      repeat rewrite Z.max_r by lia. repeat rewrite Z.min_r by lia. ring.
    + apply Z.eqb_neq in D. destruct (Z_lt_ge_dec r (7*d)).
      * repeat rewrite Z.max_l by lia. repeat rewrite Z.min_r by lia. ring.
      * assert (8*d <= r).
        { destruct (Z_lt_ge_dec r (8*d)); [|lia]. exfalso. apply D. symmetry.
          apply Z.div_unique with (r:=r-7*d); [left; lia|ring]. }
        repeat rewrite Z.max_r by lia. repeat rewrite Z.min_l by lia. ring.
Qed.

Fixpoint sevens_prefix (k : nat) (n d : Z) : Z :=
  match k with O => 0 | S j => sevens_at n d + sevens_prefix j n (10*d) end.

Lemma sevens_prefix_step : forall k n d, 0 <= n -> 0 < d ->
  n / d < 10 ^ Z.of_nat k ->
  sevens_prefix k (n+1) d = sevens_prefix k n d + count_digit7 (n/d).
Proof.
  induction k as [|k IH]; intros n d Hn Hd Hwidth.
  - cbn in Hwidth |- *. assert (n/d = 0) by (pose proof (Z.div_pos n d Hn Hd); lia).
    rewrite H. reflexivity.
  - change (sevens_at (n+1) d + sevens_prefix k (n+1) (10*d) =
            sevens_at n d + sevens_prefix k n (10*d) + count_digit7 (n/d)).
    rewrite sevens_at_step by lia.
    assert (Hdiv : n / (10*d) = n/d / 10).
    { rewrite Z.div_div by lia. f_equal; ring. }
    assert (W : n / (10*d) < 10 ^ Z.of_nat k).
    { rewrite Hdiv. apply Z.div_lt_upper_bound; [lia|].
      rewrite Nat2Z.inj_succ, Z.pow_succ_r in Hwidth by lia. lia. }
    rewrite (IH n (10*d) Hn ltac:(lia) W).
    rewrite Hdiv.
    destruct (Z.eq_dec (n/d) 0) as [->|Hnz]; [change (count_digit7 (0/10)) with 0;
      change (count_digit7 0) with 0; cbn; lia|].
    assert (Hpos : 0 < n/d) by (pose proof (Z.div_pos n d Hn Hd); lia).
    destruct (n/d mod 10 =? 7)%Z eqn:D.
    + apply Z.eqb_eq in D. rewrite (count_digit7_step_hit (n/d) Hpos D); lia.
    + apply Z.eqb_neq in D. rewrite (count_digit7_step_miss (n/d) Hpos D); lia.
Qed.

Lemma fizzbuzz_upto_le_prefix : forall i, 0 <= i <= 2147483647 ->
  fizzbuzz_upto i <= sevens_prefix 10 i 1.
Proof.
  intros i Hi. destruct Hi as [Hi Hcap]. revert Hcap.
  apply (Z.le_ind (fun j => j <= 2147483647 -> fizzbuzz_upto j <= sevens_prefix 10 j 1) _ 0); try assumption.
  - intros _. change (0 <= 0); lia.
  - intros j Hj IH Hrange. rename i into original, j into i. specialize (IH ltac:(lia)).
    replace (Z.succ i) with (i+1) by lia.
    rewrite sevens_prefix_step by (try lia; rewrite Z.div_1_r; change (i < 10000000000); lia).
    rewrite Z.div_1_r. destruct (Z.eq_dec (i mod 11) 0) as [H11|H11].
    + rewrite fizzbuzz_upto_step_div11 by lia. lia.
    + destruct (Z.eq_dec (i mod 13) 0) as [H13|H13].
      * rewrite fizzbuzz_upto_step_div13 by lia. lia.
      * rewrite fizzbuzz_upto_step_nondiv by lia. pose proof (count_digit7_nonneg i); lia.
Qed.

Lemma sevens_prefix_mono : forall i j, 0 <= i -> i <= j -> j <= 2147483647 ->
  sevens_prefix 10 i 1 <= sevens_prefix 10 j 1.
Proof.
  intros i j Hi Hij. apply (Z.le_ind (fun k => k <= 2147483647 ->
    sevens_prefix 10 i 1 <= sevens_prefix 10 k 1) _ i); try assumption.
  - intros; lia.
  - intros k Hk IH Hcap. specialize (IH ltac:(lia)).
    replace (Z.succ k) with (k+1) by lia.
    rewrite sevens_prefix_step by (try lia; rewrite Z.div_1_r; change (k < 10000000000); lia).
    pose proof (count_digit7_nonneg k). rewrite Z.div_1_r. lia.
Qed.

Lemma fizzbuzz_upto_int_bound : forall i, 0 <= i <= 2147483647 ->
  fizzbuzz_upto i <= 2147483647.
Proof.
  intros i Hi. eapply Z.le_trans; [apply fizzbuzz_upto_le_prefix; exact Hi|].
  eapply Z.le_trans; [apply (sevens_prefix_mono i 2147483647); lia|].
  vm_compute. discriminate.
Qed.


End MigratedCompanionProofs.
Export MigratedCompanionProofs.
(* END migrated companion-spec proofs *)

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  unfold fizz_buzz_safety_wit_10.
  left.
  intros.
  Intros.
  entailer!.
  assert (Hqmod : q mod 10 = 7).
  {
    rewrite <- (Z.rem_mod_nonneg q 10) by lia.
    exact PreH1.
  }
  assert (Hqdigit : count_digit7 q = 1 + count_digit7 (q / 10)).
  {
    apply count_digit7_step_hit.
    - lia.
    - exact Hqmod.
  }
  assert (Hnonneg : 0 <= count_digit7 (q / 10)).
  { apply count_digit7_nonneg. }
  assert (Hcap : fizzbuzz_upto (i_2+1) <= 2147483647).
  { apply fizzbuzz_upto_int_bound. lia. }
  assert (Hmod : i_2 mod 11 = 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  rewrite fizzbuzz_upto_step_div11 in Hcap by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  unfold fizz_buzz_safety_wit_23.
  left.
  intros.
  Intros.
  entailer!.
  assert (Hqmod : q mod 10 = 7).
  {
    rewrite <- (Z.rem_mod_nonneg q 10) by lia.
    exact PreH1.
  }
  assert (Hqdigit : count_digit7 q = 1 + count_digit7 (q / 10)).
  {
    apply count_digit7_step_hit.
    - lia.
    - exact Hqmod.
  }
  assert (Hnonneg : 0 <= count_digit7 (q / 10)).
  { apply count_digit7_nonneg. }
  assert (Hcap : fizzbuzz_upto (i_2+1) <= 2147483647).
  { apply fizzbuzz_upto_int_bound. lia. }
  assert (Hmod : i_2 mod 13 = 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  rewrite fizzbuzz_upto_step_div13 in Hcap by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  unfold fizz_buzz_entail_wit_1.
  left.
  intros.
  Intros.
  entailer!; unfold fizzbuzz_limit; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  unfold fizz_buzz_entail_wit_2.
  left.
  intros.
  Intros.
  entailer!.
  assert (Hdigit : count_digit7 i <= i) by (apply count_digit7_le_self; lia).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  unfold fizz_buzz_entail_wit_3_1.
  left.
  intros.
  Intros.
  entailer!.
  - assert (Hqmod : q mod 10 = 7).
    { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
    assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10)).
    { apply count_digit7_step_hit; [lia | exact Hqmod]. }
    pose proof PreH10 as Hbound.
    rewrite Hstep in Hbound.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    replace
      (count_2 + 1 + count_digit7 (q / 10))
      with (count_2 + (1 + count_digit7 (q / 10))) by lia.
    exact Hbound.
  - assert (Hqmod : q mod 10 = 7).
    { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
    assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10)).
    { apply count_digit7_step_hit; [lia | exact Hqmod]. }
    pose proof PreH9 as Heq.
    rewrite Hstep in Heq.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    replace
      (count_2 + 1 + count_digit7 (q / 10))
      with (count_2 + (1 + count_digit7 (q / 10))) by lia.
    exact Heq.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  unfold fizz_buzz_entail_wit_3_2.
  left.
  intros.
  Intros.
  entailer!.
  - assert (Hqmiss : q mod 10 <> 7).
    {
      intro Hcontra.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg q 10) in Hcontra by lia.
      exact Hcontra.
    }
    assert (Hstep : count_digit7 q = count_digit7 (q / 10)).
    { apply count_digit7_step_miss; [lia | exact Hqmiss]. }
    pose proof PreH10 as Hbound.
    rewrite Hstep in Hbound.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    exact Hbound.
  - assert (Hqmiss : q mod 10 <> 7).
    {
      intro Hcontra.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg q 10) in Hcontra by lia.
      exact Hcontra.
    }
    assert (Hstep : count_digit7 q = count_digit7 (q / 10)).
    { apply count_digit7_step_miss; [lia | exact Hqmiss]. }
    pose proof PreH9 as Heq.
    rewrite Hstep in Heq.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    exact Heq.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  unfold fizz_buzz_entail_wit_4.
  left.
  intros.
  Intros.
  entailer!.
  assert (Hdigit : count_digit7 i <= i) by (apply count_digit7_le_self; lia).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  unfold fizz_buzz_entail_wit_5_1.
  left.
  intros.
  Intros.
  entailer!.
  - assert (Hqmod : q mod 10 = 7).
    { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
    assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10)).
    { apply count_digit7_step_hit; [lia | exact Hqmod]. }
    pose proof PreH11 as Hbound.
    rewrite Hstep in Hbound.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    replace
      (count_2 + 1 + count_digit7 (q / 10))
      with (count_2 + (1 + count_digit7 (q / 10))) by lia.
    exact Hbound.
  - assert (Hqmod : q mod 10 = 7).
    { rewrite <- (Z.rem_mod_nonneg q 10) by lia. exact PreH1. }
    assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10)).
    { apply count_digit7_step_hit; [lia | exact Hqmod]. }
    pose proof PreH10 as Heq.
    rewrite Hstep in Heq.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    replace
      (count_2 + 1 + count_digit7 (q / 10))
      with (count_2 + (1 + count_digit7 (q / 10))) by lia.
    exact Heq.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  unfold fizz_buzz_entail_wit_5_2.
  left.
  intros.
  Intros.
  entailer!.
  - assert (Hqmiss : q mod 10 <> 7).
    {
      intro Hcontra.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg q 10) in Hcontra by lia.
      exact Hcontra.
    }
    assert (Hstep : count_digit7 q = count_digit7 (q / 10)).
    { apply count_digit7_step_miss; [lia | exact Hqmiss]. }
    pose proof PreH11 as Hbound.
    rewrite Hstep in Hbound.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    exact Hbound.
  - assert (Hqmiss : q mod 10 <> 7).
    {
      intro Hcontra.
      apply PreH1.
      rewrite <- (Z.rem_mod_nonneg q 10) in Hcontra by lia.
      exact Hcontra.
    }
    assert (Hstep : count_digit7 q = count_digit7 (q / 10)).
    { apply count_digit7_step_miss; [lia | exact Hqmiss]. }
    pose proof PreH10 as Heq.
    rewrite Hstep in Heq.
    assert (Hqquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqquot.
    exact Heq.
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  unfold fizz_buzz_entail_wit_6_1.
  left.
  intros.
  Intros.
  entailer!; try solve [match goal with |- _ <= fizzbuzz_limit _ => unfold fizzbuzz_limit; lia end];
    [ apply store_int_undef_store_int
    | (assert (Hq : q = 0) by lia;
       subst q;
       change (count_digit7 0) with 0 in PreH9;
       replace (count + 0) with count in PreH9 by lia;
       nia)
    | (assert (Hq : q = 0) by lia;
       subst q;
       change (count_digit7 0) with 0 in PreH8;
       replace (count + 0) with count in PreH8 by lia;
       assert (Himod : i mod 11 = 0) by (rewrite <- (Z.rem_mod_nonneg i 11) by lia; exact PreH6);
       pose proof (fizzbuzz_upto_step_div11 i PreH3 Himod) as Hstepfb;
       rewrite <- Hstepfb in PreH8;
       exact PreH8) ].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  unfold fizz_buzz_entail_wit_6_2.
  left.
  intros.
  Intros.
  entailer!; try solve [match goal with |- _ <= fizzbuzz_limit _ => unfold fizzbuzz_limit; lia end];
    [ apply store_int_undef_store_int
    | (assert (Hq : q = 0) by lia;
       subst q;
       change (count_digit7 0) with 0 in PreH10;
       replace (count + 0) with count in PreH10 by lia;
       nia)
    | (assert (Hq : q = 0) by lia;
       subst q;
       change (count_digit7 0) with 0 in PreH9;
       replace (count + 0) with count in PreH9 by lia;
       assert (Himod : i mod 13 = 0) by (rewrite <- (Z.rem_mod_nonneg i 13) by lia; exact PreH6);
       pose proof (fizzbuzz_upto_step_div13 i PreH3 Himod) as Hstepfb;
       rewrite <- Hstepfb in PreH9;
       exact PreH9) ].
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  unfold fizz_buzz_entail_wit_6_3.
  left.
  intros.
  Intros.
  entailer!.
  assert (Hmod11 : i mod 11 <> 0).
  {
    intro Hcontra.
    apply PreH2.
    rewrite <- (Z.rem_mod_nonneg i 11) in Hcontra by lia.
    exact Hcontra.
  }
  assert (Hmod13 : i mod 13 <> 0).
  {
    intro Hcontra.
    apply PreH1.
    rewrite <- (Z.rem_mod_nonneg i 13) in Hcontra by lia.
    exact Hcontra.
  }
  pose proof (fizzbuzz_upto_step_nondiv i PreH4 Hmod11 Hmod13) as Hstep.
  rewrite Hstep.
  exact PreH6.
  unfold fizzbuzz_limit; lia.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  unfold fizz_buzz_return_wit_1.
  left.
  intros.
  Intros.
  entailer!.
  unfold problem_36_spec_z, fizzbuzz_limit in *.
  destruct (Z_le_gt_dec 0 n_pre).
  - assert (i = n_pre) by lia. congruence.
  - assert (i = 0) by lia. subst i count.
    unfold fizzbuzz_upto. replace (Z.to_nat n_pre) with 0%nat by lia. reflexivity.
Qed.
