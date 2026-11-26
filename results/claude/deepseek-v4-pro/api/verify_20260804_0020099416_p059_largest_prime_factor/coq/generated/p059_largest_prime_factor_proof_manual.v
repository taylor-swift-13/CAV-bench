Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260804_0020099416_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260804_0020099416_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

(* Helper lemma: every integer >= 2 has a prime divisor *)
Lemma exists_prime_divisor : forall n, n >= 2 -> exists p, prime p /\ Z.divide p n.
Proof.
  refine (well_founded_induction (Z.lt_wf 2) (fun n => n >= 2 -> exists p, prime p /\ Z.divide p n) _).
  intros m IH Hm_ge2.
  destruct (prime_dec m) as [Hprime | Hnotprime].
  - exists m; split; auto. apply Z.divide_refl.
  - apply not_prime_divide in Hnotprime; [| lia].
    destruct Hnotprime as (d & Hd_range & Hdiv_dm).
    destruct Hd_range as (Hd_gt_1 & Hd_lt_m).
    assert (Hd_ge2 : d >= 2) by lia.
    assert (Hd_ge2_bound : 2 <= d) by lia.
    pose proof (IH d (conj Hd_ge2_bound Hd_lt_m) Hd_ge2) as (p & Hprime_p & Hdiv_pd).
    exists p; split; auto.
    eapply Z.divide_trans; eauto.
Qed.

(* Safety wit 5 split goals *)
Lemma proof_of_largest_prime_factor_safety_wit_5_split_goal_1 : largest_prime_factor_safety_wit_5_split_goal_1.
Proof.
  unfold largest_prime_factor_safety_wit_5_split_goal_1.
  intros n_pre n i Hmod_ne Hinv Hi Hsl.
  unfold lpf_while_inv in Hinv.
  destruct Hinv as (Hbound & _).
  assumption.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_5_split_goal_2 : largest_prime_factor_safety_wit_5_split_goal_2.
Proof.
  unfold largest_prime_factor_safety_wit_5_split_goal_2.
  intros. lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Proof.
  unfold largest_prime_factor_safety_wit_5.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_safety_wit_5_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_safety_wit_5_split_goal_2; auto. }
Qed.

(* Safety wit 6 split goals *)
Lemma proof_of_largest_prime_factor_safety_wit_6_split_goal_1 : largest_prime_factor_safety_wit_6_split_goal_1.
Proof.
  unfold largest_prime_factor_safety_wit_6_split_goal_1.
  intros. unfold lpf_while_inv in *.
  destruct H1 as (Hbound & _).
  assumption.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6_split_goal_2 : largest_prime_factor_safety_wit_6_split_goal_2.
Proof.
  unfold largest_prime_factor_safety_wit_6_split_goal_2.
  intros. lia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof.
  unfold largest_prime_factor_safety_wit_6.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_safety_wit_6_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_safety_wit_6_split_goal_2; auto. }
Qed.

(* Entail wit 1: establish outer loop invariant *)
Lemma proof_of_largest_prime_factor_entail_wit_1_split_goal_1 : largest_prime_factor_entail_wit_1_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_1_split_goal_1, lpf_inv.
  intros n_pre Hpre H2 Hmax.
  destruct Hpre as (Hgt1 & Hnotprime).
  split; [| split; [| split; [| split]]].
  - lia.
  - apply Z.mod_same; lia.
  - intros p Hprime Hp_ge2 Hp_lt_2. lia.
  - intros p Hprime Hp_ge2 Hp_lt_2 Hnotdiv. lia.
  - intros q Hprime Hq_ge2 Hdiv. exact Hdiv.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  unfold largest_prime_factor_entail_wit_1.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_entail_wit_1_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros. lia. }
Qed.

(* Entail wit 2: enter while loop from for loop *)
Lemma proof_of_largest_prime_factor_entail_wit_2_split_goal_1 : largest_prime_factor_entail_wit_2_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_2_split_goal_1, lpf_inv, lpf_while_inv.
  intros n_pre n i Hdiv_cond Hinv Hi.
  destruct Hinv as (Hn_ge2 & Hmod_npre & Hforall1 & Hforall2 & Hforall3).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - (* i+1 <= INT_MAX *)
    assert (i <= n). {
      (* From i <= n/i and i >= 2, we have i*i <= n, so i <= n *)
      nia.
    }
    assert (n <= n_pre). {
      (* n_pre mod n = 0 means n divides n_pre, so n <= n_pre *)
      apply Z.mod_divide in Hmod_npre; [| lia].
      apply Z.divide_pos_le in Hmod_npre; [| lia].
      exact Hmod_npre.
    }
    (* i <= n <= n_pre <= INT_MAX, so i+1 <= INT_MAX+1 *)
    (* But we need i+1 <= 2147483647, not INT_MAX+1 *)
    (* Actually, the bound i+1 <= 2147483647 is from lpf_while_inv definition *)
    (* Since i <= n <= n_pre <= INT_MAX = 2147483647, i+1 <= 2147483647+1 *)
    (* But the definition says i+1 <= 2147483647. Need to prove it. *)
    (* From i <= n/i and i >= 2, we have i*i <= n. Since n <= INT_MAX, i*i <= INT_MAX. *)
    (* i <= sqrt(INT_MAX) < 46341. So i+1 <= 46342 < 2147483647. *)
    (* Use the fact that n <= INT_MAX and i*i <= n to get i*i <= INT_MAX *)
    assert (i * i <= n) by nia.
    assert (n <= 2147483647) by (apply Z.mod_divide in Hmod_npre; [| lia]; apply Z.divide_pos_le in Hmod_npre; [| lia]; lia).
    assert (i * i <= 2147483647) by nia.
    (* Now i*i <= 2147483647, and i >= 2, so i <= 46340, so i+1 <= 46341 < 2147483647 *)
    nia.
  - (* n >= 2 *)
    exact Hn_ge2.
  - (* i <= n *)
    nia.
  - (* n_pre mod n = 0 *)
    exact Hmod_npre.
  - (* forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p n \/ n = p *)
    exact Hforall1.
  - (* forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p n -> p <= n *)
    exact Hforall2.
  - (* forall q, prime q -> q > i -> Z.divide q n_pre -> Z.divide q n *)
    exact Hforall3.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  unfold largest_prime_factor_entail_wit_2.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_entail_wit_2_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros. assumption. }
Qed.

(* Entail wit 3_1: after while exit via n%i != 0, re-establish outer invariant *)
Lemma proof_of_largest_prime_factor_entail_wit_3_1_split_goal_1 : largest_prime_factor_entail_wit_3_1_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_1_split_goal_1, lpf_inv, lpf_while_inv.
  intros n_pre n i Hmod_ne Hinv Hi.
  destruct Hinv as (Hbound & Hn_ge2 & Hile_n & Hmod_npre & Hforall1 & Hforall2 & Hforall3).
  split; [| split; [| split; [| split]]].
  - (* n >= 2 *)
    exact Hn_ge2.
  - (* n_pre mod n = 0 *)
    exact Hmod_npre.
  - (* forall p, prime p -> 2 <= p -> p < i+1 -> ~ Z.divide p n \/ n = p *)
    intros p Hprime Hp_ge2 Hp_lt_i1.
    assert (Hp_le_i : p <= i) by lia.
    destruct (Z.eq_dec p i).
    + subst p. left. intro Hdiv. apply Hmod_ne. apply Z.mod_divide; lia.
    + assert (p < i) by lia.
      apply Hforall1; auto.
  - (* forall p, prime p -> 2 <= p -> p < i+1 -> ~ Z.divide p n -> p <= n *)
    intros p Hprime Hp_ge2 Hp_lt_i1 Hnotdiv.
    assert (Hp_le_i : p <= i) by lia.
    destruct (Z.eq_dec p i).
    + subst p. exact Hile_n.
    + assert (p < i) by lia.
      apply Hforall2; auto.
  - (* forall q, prime q -> q >= i+1 -> Z.divide q n_pre -> Z.divide q n *)
    intros q Hprime Hq_ge_i1 Hdiv.
    assert (Hq_gt_i : q > i) by lia.
    apply Hforall3; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_1.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_entail_wit_3_1_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros. lia. }
Qed.

(* Entail wit 3_2: after while exit via n <= i, re-establish outer invariant *)
Lemma proof_of_largest_prime_factor_entail_wit_3_2_split_goal_1 : largest_prime_factor_entail_wit_3_2_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_3_2_split_goal_1, lpf_inv, lpf_while_inv.
  intros n_pre n i Hle_i Hmod_eq Hinv Hi.
  destruct Hinv as (Hbound & Hn_ge2 & Hile_n & Hmod_npre & Hforall1 & Hforall2 & Hforall3).
  split; [| split; [| split; [| split]]].
  - (* n >= 2 *)
    exact Hn_ge2.
  - (* n_pre mod n = 0 *)
    exact Hmod_npre.
  - (* forall p, prime p -> 2 <= p -> p < i+1 -> ~ Z.divide p n \/ n = p *)
    intros p Hprime Hp_ge2 Hp_lt_i1.
    assert (Hp_le_i : p <= i) by lia.
    destruct (Z.eq_dec p i).
    + subst p. right. nia.
    + assert (p < i) by lia.
      apply Hforall1; auto.
  - (* forall p, prime p -> 2 <= p -> p < i+1 -> ~ Z.divide p n -> p <= n *)
    intros p Hprime Hp_ge2 Hp_lt_i1 Hnotdiv.
    assert (Hp_le_i : p <= i) by lia.
    destruct (Z.eq_dec p i).
    + subst p. exact Hile_n.
    + assert (p < i) by lia.
      apply Hforall2; auto.
  - (* forall q, prime q -> q >= i+1 -> Z.divide q n_pre -> Z.divide q n *)
    intros q Hprime Hq_ge_i1 Hdiv.
    assert (Hq_gt_i : q > i) by lia.
    apply Hforall3; auto.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  unfold largest_prime_factor_entail_wit_3_2.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_entail_wit_3_2_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros. lia. }
Qed.

(* Entail wit 4: while loop body preserves invariant *)
Lemma proof_of_largest_prime_factor_entail_wit_4_split_goal_1 : largest_prime_factor_entail_wit_4_split_goal_1.
Proof.
  unfold largest_prime_factor_entail_wit_4_split_goal_1, lpf_while_inv.
  intros n_pre n i Hgt Hmod_eq Hinv Hi.
  destruct Hinv as (Hbound & Hn_ge2 & Hile_n & Hmod_npre & Hforall1 & Hforall2 & Hforall3).
  (* Get division facts *)
  assert (Hdiv_in : Z.divide i n) by (apply Z.mod_divide; lia).
  assert (Hdiv_npre_n : Z.divide n n_pre) by (apply Z.mod_divide; lia).
  destruct Hdiv_in as [k Hn_eq].
  destruct Hdiv_npre_n as [m Hnpre_eq].
  assert (Hk_ge2 : k >= 2) by nia.
  assert (Hk_eq : n / i = k) by (rewrite Hn_eq; rewrite Z.div_mul; [reflexivity | lia]).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - (* i + 1 <= 2147483647 *)
    exact Hbound.
  - (* n/i >= 2 *)
    rewrite Hk_eq. exact Hk_ge2.
  - (* i <= n/i *)
    rewrite Hk_eq.
    destruct (Z_lt_ge_dec k i) as [Hk_lt_i | Hk_ge_i].
    + (* k < i, contradiction *)
      destruct (exists_prime_divisor k Hk_ge2) as (p & Hprime_p & Hdiv_pk).
      assert (p <= k). { apply Z.divide_pos_le; lia. }
      assert (p < i) by lia.
      assert (2 <= p). { apply prime_ge_2; auto. }
      assert (Z.divide p n). { rewrite Hn_eq; apply Z.divide_mul_r; auto. }
      destruct (Hforall1 p Hprime_p) as [Hcase | Hcase].
      { apply Hcase; [lia| lia| exact H0]. }
      { apply Hcase; [lia| lia]. }
      exfalso.
      { apply Hcase; exact H1. }
      { exfalso; nia. }
    + lia.
  - (* n_pre mod (n/i) = 0 *)
    rewrite Hk_eq.
    apply Z.mod_divide; [lia|].
    rewrite Hnpre_eq.
    exists (m * i).
    lia.
  - (* forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p (n/i) \/ (n/i) = p *)
    intros p Hprime Hp_ge2 Hp_lt_i.
    left.
    rewrite Hk_eq.
    intro Hdiv_pk.
    assert (Z.divide p n). { rewrite Hn_eq; apply Z.divide_mul_r; auto. }
    destruct (Hforall1 p Hprime Hp_ge2 Hp_lt_i) as [Hnotdiv | Heq].
    { apply Hnotdiv; exact H0. }
    { exfalso. nia. }
  - (* forall p, prime p -> 2 <= p -> p < i -> ~ Z.divide p (n/i) -> p <= n/i *)
    intros p Hprime Hp_ge2 Hp_lt_i Hnotdiv.
    rewrite Hk_eq in Hnotdiv.
    apply Hforall2 in Hnotdiv; [| exact Hprime | exact Hp_ge2 | exact Hp_lt_i].
    rewrite Hk_eq.
    nia.
  - (* forall q, prime q -> q > i -> Z.divide q n_pre -> Z.divide q (n/i) *)
    intros q Hprime Hq_gt_i Hdiv_q_npre.
    apply Hforall3 in Hdiv_q_npre; auto.
    rewrite Hk_eq.
    rewrite Hn_eq in Hdiv_q_npre.
    apply prime_mult in Hdiv_q_npre; [| exact Hprime].
    destruct Hdiv_q_npre as [Hdiv_qk | Hdiv_qi].
    + exact Hdiv_qk.
    + apply Z.divide_pos_le in Hdiv_qi; [| lia].
      lia.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  unfold largest_prime_factor_entail_wit_4.
  left.
  intros. simpl.
  apply hoare_conj.
  { apply hoare_assertion_pure. intros.
    apply proof_of_largest_prime_factor_entail_wit_4_split_goal_1; auto. }
  { apply hoare_assertion_pure. intros. assumption. }
Qed.

(* Return wit: establish postcondition from outer loop invariant on exit *)
Lemma proof_of_largest_prime_factor_return_wit_1_split_goal_1 : largest_prime_factor_return_wit_1_split_goal_1.
Proof.
  unfold largest_prime_factor_return_wit_1_split_goal_1, problem_59_spec, lpf_inv.
  intros n_pre n i Hexit Hinv Hi.
  destruct Hinv as (Hn_ge2 & Hmod_npre & Hforall1 & Hforall2 & Hforall3).
  (* Need to prove: prime n /\ (n | n_pre) /\ (forall q, prime q /\ (q | n_pre) -> q <= n) *)
  split; [| split].
  - (* n is prime *)
    (* From Hexit: i > n/i, so i*i > n. Since n >= 2, n has no factor <= sqrt(n).
       If n were composite, it would have a prime factor p <= sqrt(n) < i.
       But Hforall1 says no prime < i divides n. Contradiction. *)
    destruct (prime_dec n) as [Hprime | Hnotprime].
    + exact Hprime.
    + apply not_prime_divide in Hnotprime; [| lia].
      destruct Hnotprime as (d & Hd_range & Hdiv_dn).
      destruct Hd_range as (Hd_gt_1 & Hd_lt_n).
      (* Need to get a prime divisor of d, which is < n and < i *)
      assert (Hd_ge2 : d >= 2) by lia.
      destruct (exists_prime_divisor d Hd_ge2) as (p & Hprime_p & Hdiv_pd).
      assert (p <= d). { apply Z.divide_pos_le; lia. }
      assert (p < i). {
        (* From Hexit: i > n/i, so i*i > n. Also p <= d < n, and p divides n.
           If p >= i, then p*i > i*i > n, but p*d <= d*n...
           Actually, use the fact that p divides n, so p <= n. And i*i > n, so
           p < i (otherwise p >= i and p*p >= i*i > n >= p, contradiction). *)
        assert (Z.divide p n) by (eapply Z.divide_trans; eauto).
        apply Z.divide_pos_le in H0; [| lia].
        assert (p * i > n). {
          (* Since p >= 2 and i*i > n, we have p*i >= 2*i > i*i > n? Not necessarily *)
          (* Actually, p >= 2 and i > n/i, so i*i > n. If p >= i, then p*i >= i*i > n. *)
          (* But we only know p <= n and p divides n, not p >= i. *)
          (* Let's prove p < i by contradiction: if p >= i, then since p divides n, n >= p >= i *)
          (* But we also have i*i > n, so p >= i implies p*p >= i*i > n, but p <= n, contradiction *)
          nia.
        }
        nia.
      }
      assert (Hp_ge2 : 2 <= p) by (apply prime_ge_2; auto).
      assert (Z.divide p n) by (eapply Z.divide_trans; eauto).
      destruct (Hforall1 p Hprime_p Hp_ge2 H0) as [Hnotdiv | Heq].
      * exfalso. apply Hnotdiv. exact H1.
      * exfalso. nia.
  - split.
    + (* n | n_pre *)
      apply Z.mod_divide; lia.
    + (* forall q, prime q /\ (q | n_pre) -> q <= n *)
      intros q (Hprime_q & Hdiv_q_npre).
      destruct (Z_lt_le_dec q n).
      * (* q < n, need to show q < n -> q <= n, trivial *)
        lia.
      * (* q >= n *)
        (* From Hforall3, since q >= n >= i? Actually, we know q >= n.
           From i*i > n and q >= n, we have q > i. *)
        (* Hforall3: forall q, prime q -> q >= i -> Z.divide q n_pre -> Z.divide q n *)
        (* Since q divides n_pre and q divides n (from Hforall3), and q >= n,
           we have q = n (since q divides n and q >= n). *)
        assert (q >= i) by nia.
        apply Hforall3 in Hdiv_q_npre; [| exact Hprime_q | exact H0].
        apply Z.divide_pos_le in Hdiv_q_npre; [| lia].
        lia.
Qed.

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  unfold largest_prime_factor_return_wit_1.
  left.
  intros. simpl.
  apply hoare_assertion_pure. intros.
  apply proof_of_largest_prime_factor_return_wit_1_split_goal_1; auto.
Qed.