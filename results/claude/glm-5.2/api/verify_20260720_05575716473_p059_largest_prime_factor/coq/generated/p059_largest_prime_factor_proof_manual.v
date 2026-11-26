Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Import Coq.ZArith.Znumtheory.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260720_05575716473_p059_largest_prime_factor Require Import p059_largest_prime_factor_goal.
From SimpleC.EE.CAV.verify_20260720_05575716473_p059_largest_prime_factor Require Import p059_largest_prime_factor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p059_largest_prime_factor.
Local Open Scope sac.

(* Helper lemmas (number-theoretic facts needed to discharge the manual
   witnesses; the case_lib / deps spec is read-only and ships no helpers,
   so these fully-proved lemmas live here). *)

Lemma exists_prime_divisor : forall k, 2 <= k -> exists p, prime p /\ (p | k).
Proof.
  intros k. induction k as [k IH] using (well_founded_induction (Z.lt_wf 0)).
  intros Hk.
  destruct (prime_dec k) as [Hp | Hnp].
  - exists k. split. assumption. apply Z.divide_refl.
  - assert (Hk2 : 1 < k) by lia.
    apply not_prime_divide in Hnp; [|assumption].
    destruct Hnp as [d [Hd Hdk]].
    assert (Hd2 : 2 <= d) by lia.
    assert (Hd0 : 0 <= d) by lia.
    destruct (IH d (conj Hd0 (proj2 Hd)) Hd2) as [p [Hp Hpd]].
    exists p. split; [exact Hp | ].
    apply Z.divide_trans with (m := d); [exact Hpd | exact Hdk].
Qed.

Lemma composite_has_small_divisor :
  forall m, 2 <= m -> ~ prime m -> exists s, 2 <= s /\ (s | m) /\ s * s <= m.
Proof.
  intros m Hm Hnp.
  assert (Hm2 : 1 < m) by lia.
  apply not_prime_divide in Hnp; [|assumption].
  destruct Hnp as [d [Hd Hdm]].
  assert (Hd2 : 2 <= d) by lia.
  destruct Hdm as [e He].
  assert (He2 : 2 <= e) by nia.
  destruct (Z_le_gt_dec d e) as [Hle | Hgt].
  - exists d. repeat split; [assumption | | ].
    + unfold Z.divide. exists e. lia.
    + nia.
  - exists e. repeat split; [assumption | | ].
    + unfold Z.divide. exists d. lia.
    + nia.
Qed.

Lemma small_prime_factor :
  forall m, 2 <= m -> ~ prime m -> exists p, prime p /\ (p | m) /\ p * p <= m.
Proof.
  intros m Hm Hnp.
  destruct (composite_has_small_divisor m Hm Hnp) as [s [Hs2 [Hsm Hss]]].
  destruct (exists_prime_divisor s Hs2) as [p [Hp Hps]].
  assert (Hpsm : (p | m))
    by (apply Z.divide_trans with (m := s); [exact Hps | exact Hsm]).
  assert (Hspos : 0 < s) by lia.
  assert (Hple : p <= s) by (apply Z.divide_pos_le; [exact Hspos | exact Hps]).
  assert (H2p : 2 <= p) by (apply prime_ge_2; exact Hp).
  exists p. split; [exact Hp | split; [exact Hpsm | nia]].
Qed.

Lemma quot_eq_div : forall n i, 0 <= n -> 0 < i -> n ÷ i = n / i.
Proof. intros n i Hn Hi. apply (proj1 (Zquotrem_Zdiv_eucl_pos n i Hn Hi)). Qed.

Lemma i_le_div_implies_sq :
  forall n i, 0 <= i -> 2 <= i -> 0 <= n -> i <= n / i -> i * i <= n.
Proof.
  intros n i Hi0 Hi2 Hn0 Hle.
  assert (Hine : i <> 0) by lia.
  pose proof (Z.div_mod n i Hine) as Hd.
  assert (Hmod0 : 0 <= n mod i) by (apply Z.mod_pos_bound; lia).
  nia.
Qed.

Lemma i_gt_div_implies_sq :
  forall n i, 0 <= n -> 2 <= i -> i > n / i -> i * i > n.
Proof.
  intros n i Hn Hi Hgt.
  assert (Hine : i <> 0) by lia.
  pose proof (Z.div_mod n i Hine) as Hd.
  assert (Hmodb : 0 <= n mod i /\ n mod i < i) by (apply Z.mod_pos_bound; lia).
  destruct Hmodb as [Hmod0 Hmod1].
  assert (Hdile : n / i <= i - 1) by lia.
  nia.
Qed.

(* ===== Safety witnesses (i++ overflow at for-loop update). ===== *)

Lemma proof_of_largest_prime_factor_safety_wit_5 : largest_prime_factor_safety_wit_5.
Proof.
  left. pre_process. entailer!.
  unfold lpf_while_inv in PreH7; destruct PreH7 as [Hia _]; exact Hia.
Qed.

Lemma proof_of_largest_prime_factor_safety_wit_6 : largest_prime_factor_safety_wit_6.
Proof.
  left. pre_process. entailer!.
  unfold lpf_while_inv in PreH8; destruct PreH8 as [Hia _]; exact Hia.
Qed.

(* ===== Entailment witnesses (invariant initialization / preservation). ===== *)

Lemma proof_of_largest_prime_factor_entail_wit_1 : largest_prime_factor_entail_wit_1.
Proof.
  left. pre_process. entailer!.
  unfold lpf_inv. repeat split.
  - lia.
  - assert (Hne : n_pre <> 0) by lia.
    apply (proj2 (Z.mod_divide n_pre n_pre Hne)). apply Z.divide_refl.
  - intros p Hp H2p Hplt. assert False by lia. contradiction.
  - intros p Hp H2p Hplt Hnd. assert False by lia. contradiction.
  - intros q Hq Hqi Hd. exact Hd.
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_2 : largest_prime_factor_entail_wit_2.
Proof.
  left. pre_process. entailer!.
  unfold lpf_while_inv, lpf_inv in *.
  destruct PreH7 as [Hn2 [Hmod [Hc3 [Hc4 Hc5]]]].
  assert (Hdiveq : n ÷ i = n / i) by (apply quot_eq_div; lia).
  assert (Hi2n : i * i <= n) by (apply i_le_div_implies_sq; [lia|lia|lia|lia]).
  repeat split.
  - assert (Hii : i + 1 <= i * i) by nia. lia.
  - exact Hn2.
  - nia.
  - exact Hmod.
  - exact Hc3.
  - exact Hc4.
  - intros q Hq Hqgt Hdnpre. apply Hc5; [exact Hq | lia | exact Hdnpre].
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_1 : largest_prime_factor_entail_wit_3_1.
Proof.
  left. pre_process. entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH7 as [Hwia [Hn2 [Hin [Hmod [Hc3 [Hc4 Hc5]]]]]].
  repeat split.
  - exact Hn2.
  - exact Hmod.
  - intros p Hp H2p Hplt.
    assert (Hp_i : p < i \/ p = i) by lia.
    destruct Hp_i as [Hplti | Hpi].
    + apply Hc3; [exact Hp | exact H2p | exact Hplti].
    + left. subst p. assert (Hine : i <> 0) by lia.
      intros Hdvd. apply (proj2 (Z.rem_divide n i Hine)) in Hdvd.
      apply PreH1. exact Hdvd.
  - intros p Hp H2p Hplt Hnd.
    assert (Hp_i : p < i \/ p = i) by lia.
    destruct Hp_i as [Hplti | Hpi].
    + apply Hc4; [exact Hp | exact H2p | exact Hplti | exact Hnd].
    + subst p. exact Hin.
  - intros q Hq Hqi Hdnpre. apply Hc5; [exact Hq | lia | exact Hdnpre].
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_3_2 : largest_prime_factor_entail_wit_3_2.
Proof.
  left. pre_process. entailer!.
  unfold lpf_inv, lpf_while_inv in *.
  destruct PreH8 as [Hwia [Hn2 [Hin [Hmod [Hc3 [Hc4 Hc5]]]]]].
  repeat split.
  - exact Hn2.
  - exact Hmod.
  - intros p Hp H2p Hplt.
    assert (Hp_i : p < i \/ p = i) by lia.
    destruct Hp_i as [Hplti | Hpi].
    + apply Hc3; [exact Hp | exact H2p | exact Hplti].
    + right. subst p.
      assert (Hine : i <> 0) by lia.
      assert (Hdvd : Z.divide i n) by (apply (proj1 (Z.rem_divide n i Hine)); exact PreH2).
      destruct Hdvd as [k Hk].
      assert (Hk1 : 1 <= k) by nia.
      assert (Hk_le : k <= 1) by nia.
      nia.
  - intros p Hp H2p Hplt Hnd.
    assert (Hp_i : p < i \/ p = i) by lia.
    destruct Hp_i as [Hplti | Hpi].
    + apply Hc4; [exact Hp | exact H2p | exact Hplti | exact Hnd].
    + subst p. exact Hin.
  - intros q Hq Hqi Hdnpre. apply Hc5; [exact Hq | lia | exact Hdnpre].
Qed.

Lemma proof_of_largest_prime_factor_entail_wit_4 : largest_prime_factor_entail_wit_4.
Proof.
  left. pre_process. entailer!.
  unfold lpf_while_inv in *.
  destruct PreH8 as [Hwia [Hn2 [Hin [Hmod [Hc3 [Hc4 Hc5]]]]]].
  assert (Hine : i <> 0) by lia.
  assert (Hnne : n = i * (n ÷ i)).
  { apply (proj2 (Z.quot_exact n i Hine)). exact PreH2. }
  assert (Hdi2 : 2 <= n ÷ i) by nia.
  assert (Hdipos : 0 < n ÷ i) by lia.
  assert (Hn_ndiv : Z.divide (n ÷ i) n) by (unfold Z.divide; exists i; lia).
  assert (Hi_le : i <= n ÷ i).
  { destruct (exists_prime_divisor (n ÷ i) Hdi2) as [p [Hp Hpd]].
    assert (Hp_n : Z.divide p n)
      by (apply Z.divide_trans with (m := n ÷ i); [exact Hpd | exact Hn_ndiv]).
    assert (Hp_ge_i : i <= p).
    { destruct (Z_le_gt_dec i p) as [Hle | Hgt].
      - exact Hle.
      - exfalso.
        assert (H2p : 2 <= p) by (apply prime_ge_2; exact Hp).
        assert (Hplti : p < i) by lia.
        destruct (Hc3 p Hp H2p Hplti) as [Hnd | Heq].
        + apply Hnd; exact Hp_n.
        + assert (Hp_le_di : p <= n ÷ i)
            by (apply Z.divide_pos_le; [exact Hdipos | exact Hpd]).
          nia. }
    assert (Hp_le_di : p <= n ÷ i)
      by (apply Z.divide_pos_le; [exact Hdipos | exact Hpd]).
    lia. }
  repeat split.
  - exact Hwia.
  - lia.
  - exact Hi_le.
  - (* n_pre mod (n ÷ i) = 0 *)
    assert (Hnne0 : n <> 0) by lia.
    assert (Hdine0 : n ÷ i <> 0) by lia.
    assert (Hnnpre : Z.divide n n_pre)
      by (apply (proj1 (Z.mod_divide n_pre n Hnne0)); exact Hmod).
    assert (Hdinnpre : Z.divide (n ÷ i) n_pre)
      by (apply Z.divide_trans with (m := n); [exact Hn_ndiv | exact Hnnpre]).
    apply (proj2 (Z.mod_divide n_pre (n ÷ i) Hdine0)); exact Hdinnpre.
  - (* clause 3: forall p prime 2<=p p<i: ~ (p | n÷i) \/ n÷i = p *)
    intros p Hp H2p Hplt.
    left. intros Hpdn.
    assert (Hp_n : Z.divide p n)
      by (apply Z.divide_trans with (m := n ÷ i); [exact Hpdn | exact Hn_ndiv]).
    assert (H2p' : 2 <= p) by (apply prime_ge_2; exact Hp).
    destruct (Hc3 p Hp H2p' Hplt) as [Hnd | Heq].
    + apply Hnd; exact Hp_n.
    + exfalso. lia.
  - (* clause 4: forall p prime 2<=p p<i: ~ (p | n÷i) -> p <= n÷i *)
    intros p Hp H2p Hplt Hnd. lia.
  - (* clause 5: forall q prime q>i: (q | n_pre) -> (q | n÷i) *)
    intros q Hq Hqgt Hdnpre.
    assert (Hq_n : Z.divide q n)
      by (apply Hc5; [exact Hq | lia | exact Hdnpre]).
    assert (Hq_n_eq : Z.divide q (i * (n ÷ i))).
    { rewrite <- Hnne. exact Hq_n. }
    destruct (prime_mult q Hq i (n ÷ i) Hq_n_eq) as [Hqi | Hqdi].
    + exfalso.
      assert (Hipos : 0 < i) by lia.
      assert (Hqile : q <= i) by (apply Z.divide_pos_le; [exact Hipos | exact Hqi]).
      lia.
    + exact Hqdi.
  - (* (n ÷ i) <= n_pre *)
    assert (Hine : i <> 0) by lia.
    assert (Hndiv2 : Z.divide (n ÷ i) n).
    { unfold Z.divide. exists i. apply (proj2 (Z.quot_exact n i Hine)). exact PreH2. }
    assert (Hdi_le_n : n ÷ i <= n) by (apply Z.divide_pos_le; [lia | exact Hndiv2]).
    lia.
  - (* 2 <= n ÷ i *)
    assert (Hine : i <> 0) by lia.
    assert (Hnd2 : n = i * (n ÷ i)) by (apply (proj2 (Z.quot_exact n i Hine)); exact PreH2).
    nia.
Qed.

(* ===== Return witness (functional correctness). ===== *)

Lemma proof_of_largest_prime_factor_return_wit_1 : largest_prime_factor_return_wit_1.
Proof.
  left. pre_process. entailer!.
  unfold problem_59_spec, lpf_inv in *.
  destruct PreH7 as [Hn2 [Hmod [Hc3 [Hc4 Hc5]]]].
  assert (Hdiveq : n ÷ i = n / i) by (apply quot_eq_div; lia).
  assert (Hi2n : i * i > n) by (apply i_gt_div_implies_sq; [lia | lia | lia]).
  assert (Hnprime : prime n).
  { destruct (prime_dec n) as [Hn | Hnp].
    - exact Hn.
    - exfalso.
      assert (Hn2le : 2 <= n) by lia.
      destruct (small_prime_factor n Hn2le Hnp) as [p [Hp [Hpdn Hpsq]]].
      assert (Hp_lt_i : p < i) by nia.
      assert (H2p : 2 <= p) by (apply prime_ge_2; exact Hp).
      destruct (Hc3 p Hp H2p Hp_lt_i) as [Hnd | Heq].
      + apply Hnd; exact Hpdn.
      + nia. }
  split.
  - exact Hnprime.
  - split.
    + assert (Hnne0 : n <> 0) by lia.
      apply (proj1 (Z.mod_divide n_pre n Hnne0)); exact Hmod.
    + intros q [Hq Hdqnpre].
    destruct (Z_le_gt_dec i q) as [Hle | Hgt].
    * (* i <= q: Hc5 -> (q | n) -> q = n *)
      assert (Hqn : Z.divide q n)
        by (apply Hc5; [exact Hq | lia | exact Hdqnpre]).
      assert (Heq : q = n) by (exact (prime_div_prime q n Hq Hnprime Hqn)).
      lia.
    * (* q < i *)
      assert (H2q : 2 <= q) by (apply prime_ge_2; exact Hq).
      assert (Hqne0 : q <> 0) by lia.
      destruct (Z.eq_dec (n mod q) 0) as [Hmq | Hmq].
      ** assert (Hqn : Z.divide q n)
          by (apply (proj1 (Z.mod_divide n q Hqne0)); exact Hmq).
        assert (Heq : q = n) by (exact (prime_div_prime q n Hq Hnprime Hqn)).
        lia.
      ** assert (Hnd : ~ Z.divide q n)
          by (intros Hqn; apply (proj2 (Z.mod_divide n q Hqne0)) in Hqn; apply Hmq; exact Hqn).
        apply Hc4; [exact Hq | exact H2q | lia | exact Hnd].
Qed.
