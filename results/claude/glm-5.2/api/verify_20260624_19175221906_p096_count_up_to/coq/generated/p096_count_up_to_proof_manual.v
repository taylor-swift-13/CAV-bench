Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Coq.Arith.Wf_nat.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260624_19175221906_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Require Import Coq.ZArith.Znumtheory.
Local Open Scope sac.

(* ====== Helper lemmas ====== *)

Lemma sorted_lt_head_le : forall (x : Z) l j d,
  Sorted Z.lt (x :: l) ->
  (j < length l)%nat ->
  x < nth j l d.
Proof.
  intros x l. revert x.
  induction l as [|y l IH]; intros x j d Hs Hj.
  - simpl in Hj. lia.
  - inversion Hs; subst.
    destruct j as [|j'].
    + simpl. inversion H2; subst. lia.
    + simpl. apply Z.lt_trans with y.
      * inversion H2; subst; lia.
      * apply IH; auto. simpl in Hj. lia.
Qed.

Lemma sorted_lt_nth_lt : forall (l : list Z) (i j : nat) (d : Z),
  Sorted Z.lt l ->
  (i < j)%nat -> (j < length l)%nat ->
  nth i l d < nth j l d.
Proof.
  intros l i j d Hs Hij Hj.
  generalize dependent i. generalize dependent j. generalize dependent l.
  induction l as [|x l IH]; intros Hs j Hj i Hij.
  - simpl in Hj. lia.
  - inversion Hs; subst.
    destruct j as [|j']; [lia |].
    destruct i as [|i'].
    + simpl. apply sorted_lt_head_le with (j := j'); auto. simpl in Hj. lia.
    + simpl. apply IH; auto; try lia. simpl in Hj. lia.
Qed.

Lemma sorted_lt_Znth_mono : forall (l : list Z) i j,
  Sorted Z.lt l ->
  0 <= i -> i <= j -> j < Zlength l ->
  Znth i l 0 <= Znth j l 0.
Proof.
  intros l i j Hs H1 H2 H3.
  unfold Znth.
  destruct (Z.eq_dec i j).
  - subst. lia.
  - assert (Hlt : nth (Z.to_nat i) l 0 < nth (Z.to_nat j) l 0).
    { apply sorted_lt_nth_lt; auto.
      - apply Z2Nat.inj_lt; lia.
      - rewrite Zlength_correct in H3. apply Nat2Z.inj_lt. rewrite Z2Nat.id; lia. }
    lia.
Qed.

Lemma In_Znth_aux : forall (l : list Z) x,
  In x l ->
  exists k, 0 <= k < Zlength l /\ Znth k l 0 = x.
Proof.
  intros l x Hin.
  apply In_nth with (d := 0) in Hin.
  destruct Hin as [n [Hn Heq]].
  exists (Z.of_nat n). split.
  - rewrite Zlength_correct. split; [lia | apply Nat2Z.inj_lt; auto].
  - unfold Znth. rewrite Nat2Z.id. auto.
Qed.

Lemma Znth_In_aux : forall {A: Type} (n: Z) (l: list A) (d: A),
  0 <= n < Zlength l ->
  In (Znth n l d) l.
Proof.
  intros A n l d Hn.
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in Hn.
  destruct Hn as [HH1 HH2].
  apply Z2Nat.inj_lt in HH2; [|lia|lia].
  rewrite Nat2Z.id in HH2. exact HH2.
Qed.

Lemma sqrt_le_div : forall (p i : Z),
  0 < p -> p * p <= i -> p <= i / p.
Proof.
  intros p i Hp Hi.
  apply Z.div_le_lower_bound; lia.
Qed.

Lemma exists_prime_divisor : forall n,
  2 <= n -> exists p, prime p /\ (p | n).
Proof.
  intros n Hn.
  remember (Z.to_nat n) as fuel.
  generalize dependent n.
  induction fuel as [fuel IH] using (well_founded_induction lt_wf).
  intros n Hn Hfuel.
  destruct (prime_dec n) as [Hp | Hnp].
  - exists n. split; auto. exists 1. lia.
  - destruct (not_prime_divide n) as [d [Hd Hdiv]]; [lia | exact Hnp |].
    assert (Hd2 : 2 <= d) by lia.
    destruct Hdiv as [q Hq].
    assert (Hq_pos : 0 < q) by nia.
    destruct (IH (Z.to_nat d)) with (n := d) as [p [Hp Hpd]]; auto.
    + subst fuel. apply Z2Nat.inj_lt; lia.
    + destruct Hpd as [k Hk].
      exists p. split; auto. exists (k * q). subst d. nia.
Qed.

Lemma prime_from_no_small_prime :
  forall i, 2 <= i ->
  (forall p, prime p -> 2 <= p -> p * p <= i -> ~ (p | i)) ->
  prime i.
Proof.
  intros i Hi Hnp.
  destruct (prime_dec i) as [|Hni]; auto.
  exfalso.
  destruct (not_prime_divide i ltac:(lia) Hni) as [d [Hd Hdiv]].
  destruct Hdiv as [q Hq].
  assert (Hq_pos : 0 < q) by nia.
  assert (Hd_pos : 0 < d) by lia.
  assert (Hq_ge2 : 2 <= q) by nia.
  destruct (Z_le_dec d q) as [Hle | Hgt].
  - assert (Hdd : d * d <= i) by nia.
    destruct (exists_prime_divisor d) as [p [Hp Hpd]]; [lia |].
    pose proof (prime_ge_2 p Hp) as Hp2.
    destruct Hpd as [k Hk].
    assert (Hk_pos : 0 < k) by nia.
    assert (Hp_le_d : p <= d) by nia.
    assert (Hpp_pd : p * p <= d * d) by nia.
    assert (Hpp_le : p * p <= i) by lia.
    assert (Hpi : (p | i)).
    { exists (k * q). subst d. nia. }
    apply (Hnp p); auto.
  - assert (Hqq : q * q < i) by nia.
    destruct (exists_prime_divisor q) as [p [Hp Hpq]]; auto.
    pose proof (prime_ge_2 p Hp) as Hp2.
    destruct Hpq as [k Hk].
    assert (Hk_pos : 0 < k) by nia.
    assert (Hp_le_q : p <= q) by nia.
    assert (Hpp_pq : p * p <= q * q) by nia.
    assert (Hpp_le : p * p <= i) by lia.
    assert (Hpi : (p | i)).
    { exists (k * d). subst q. nia. }
    apply (Hnp p); auto.
Qed.

Lemma znth_pos_2 : forall i l j,
  count_up_to_state i l ->
  0 <= j < Zlength l ->
  2 <= Znth j l 0.
Proof.
  intros i l j Hc Hj.
  unfold count_up_to_state in Hc.
  destruct Hc as [_ [_ [Hbnd _]]].
  pose proof (Znth_In_aux j l 0) as Hin.
  apply Hin in Hj. apply Hbnd in Hj. lia.
Qed.

Lemma prime_i_from_test_full : forall i result_2,
  2 <= i ->
  count_up_to_state i result_2 ->
  (forall k, 0 <= k < Zlength result_2 ->
     Znth k result_2 0 <= i / Znth k result_2 0 ->
     i mod Znth k result_2 0 <> 0) ->
  prime i.
Proof.
  intros i result_2 Hi Hcs Htest.
  apply prime_from_no_small_prime; auto.
  intros p Hp Hp2 Hpp Hpi.
  assert (Hp_lt_i : p < i).
  { destruct (Z.eq_dec p i).
    - subst. nia.
    - assert (p < i \/ p > i) by lia. destruct H; auto. nia. }
  unfold count_up_to_state in Hcs.
  destruct Hcs as [_ [_ [_ [Hall _]]]].
  assert (Hpin : In p result_2) by (apply Hall; auto; lia).
  apply In_Znth_aux in Hpin. destruct Hpin as [k [Hkr Hkv]].
  apply (Htest k); auto.
  - rewrite Hkv. apply sqrt_le_div; lia.
  - rewrite Hkv. apply Zdivide_mod. auto.
Qed.

Lemma prime_i_from_test_partial : forall i result_2 j,
  2 <= i ->
  count_up_to_state i result_2 ->
  0 <= j < Zlength result_2 ->
  Znth j result_2 0 > i / Znth j result_2 0 ->
  (forall k, 0 <= k < j ->
     Znth k result_2 0 <= i / Znth k result_2 0 ->
     i mod Znth k result_2 0 <> 0) ->
  prime i.
Proof.
  intros i result_2 j Hi Hcs Hj Hgt Htest.
  apply prime_from_no_small_prime; auto.
  intros p Hp Hp2 Hpp Hpi.
  assert (Hp_lt_i : p < i).
  { destruct (Z.eq_dec p i).
    - subst. nia.
    - assert (p < i \/ p > i) by lia. destruct H; auto. nia. }
  unfold count_up_to_state in Hcs.
  destruct Hcs as [_ [_ [Hbnd [Hall [Hs _]]]]].
  assert (Hpin : In p result_2) by (apply Hall; auto; lia).
  apply In_Znth_aux in Hpin. destruct Hpin as [k [Hkr Hkv]].
  assert (Hpj_pos : 2 <= Znth j result_2 0).
  { apply Hbnd. apply Znth_In_aux. lia. }
  assert (Hsq : Znth j result_2 0 * Znth j result_2 0 > i).
  { set (q := Znth j result_2 0).
    set (qq := i / q).
    assert (Hgt2 : q > qq) by (unfold q, qq; exact Hgt).
    assert (Hqp : 0 < q) by lia.
    pose proof (Z.div_mod i q ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound i q Hqp) as Hmb.
    change (i / q) with qq in Hdm.
    nia. }
  assert (Hkj : k < j).
  { destruct (Z_lt_dec k j); auto. exfalso.
    assert (Hge : Znth j result_2 0 <= Znth k result_2 0).
    { apply sorted_lt_Znth_mono with (l := result_2); auto; try lia. }
    rewrite Hkv in Hge.
    nia. }
  apply (Htest k); auto.
  - lia.
  - rewrite Hkv. apply sqrt_le_div; lia.
  - rewrite Hkv. apply Zdivide_mod. auto.
Qed.

Lemma count_up_to_state_extend_prime : forall i result,
  2 <= i ->
  count_up_to_state i result ->
  prime i ->
  count_up_to_state (i + 1) (result ++ i :: nil).
Proof.
  intros i result Hi Hcs Hpr.
  unfold count_up_to_state in Hcs |- *.
  destruct Hcs as [Hi2 [Hlen [Hbnd [Hall [Hs Hnd]]]]].
  split. lia.
  split.
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  split.
  { intros p Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    - apply Hbnd in Hin. split; [lia | intuition].
    - simpl in Hin. destruct Hin as [Hin | Hin]; [|contradiction].
      subst p. split; [lia | auto]. }
  split.
  { intros p Hrng Hpr2.
    apply in_or_app.
    assert (p = i \/ p < i) by lia.
    destruct H as [Hpi | Hpl].
    - right. subst. simpl. left. reflexivity.
    - left. apply Hall; auto. lia. }
  split.
  - clear -Hs Hbnd Hpr Hi.
    induction result.
    + simpl. constructor; constructor.
    + simpl. inversion Hs; subst.
      assert (Hcons : Sorted Z.lt (result ++ i :: nil)).
      { apply IHresult; auto.
        intros p Hin. apply Hbnd. simpl. right. auto. }
      constructor; auto.
      destruct result as [|x l].
      * simpl. constructor.
        assert (HinA : In a (a :: nil)) by (simpl; auto).
        apply Hbnd in HinA. destruct HinA as [Hrng _]. lia.
      * simpl. inversion H2; subst. simpl in *. constructor. auto.
  - clear Hi Hi2 Hlen Hall Hpr.
    induction result as [|a l IH].
    + simpl. apply NoDup_cons; [intro HF; inversion HF | apply NoDup_nil].
    + simpl. inversion Hnd; subst.
      apply NoDup_cons.
      * intros HinA. apply in_app_or in HinA. destruct HinA as [HH|HH].
        { contradiction. }
        { simpl in HH. destruct HH as [HH|HH]; [|contradiction]. subst.
          assert (HinAA : In a (a :: l)) by (simpl; auto).
          apply Hbnd in HinAA. destruct HinAA as [Hrng _]. lia. }
      * apply IH.
        { intros p Hin. apply Hbnd. simpl. right. auto. }
        { inversion Hs; auto. }
        { exact H2. }
Qed.

Lemma count_up_to_state_extend_composite : forall i result,
  2 <= i ->
  count_up_to_state i result ->
  ~ prime i ->
  count_up_to_state (i + 1) result.
Proof.
  intros i result Hi Hcs Hnp.
  unfold count_up_to_state in Hcs |- *.
  destruct Hcs as [Hi2 [Hlen [Hbnd [Hall [Hs Hnd]]]]].
  split. lia.
  split. lia.
  split.
  { intros p Hin. apply Hbnd in Hin. split; [lia | intuition]. }
  split.
  { intros p Hrng Hpr.
    assert (p = i \/ p < i) by lia.
    destruct H as [Hpi | Hpl]; [|apply Hall; auto; lia].
    subst. contradiction. }
  split; auto.
Qed.

(* ====== Witness proofs ====== *)

Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process.
  replace (j - 0) with j by lia.
  assert (Hpos : 2 <= Znth j result 0).
  { eapply znth_pos_2; eauto. lia. }
  entailer!.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process.
  replace (j - 0) with j by lia.
  assert (Hpos : 2 <= Znth j result 0).
  { eapply znth_pos_2; eauto. lia. }
  entailer!.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  rewrite (IntArray.seg_empty retval_2 0 0).
  sep_apply IntArray.undef_full_to_undef_seg.
  entailer!.
  unfold count_up_to_state.
  split; [|split;[|split;[|split;[|split]]]].
  - lia.
  - rewrite Zlength_nil. lia.
  - intros q Hq. inversion Hq.
  - intros q Hq _. lia.
  - constructor.
  - constructor.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Proof.
  pre_process.
  Exists result_2.
  entailer!.
  unfold prime_test_state.
  split; [|split;[|split]].
  - rewrite <- H7. lia.
  - lia.
  - intros k Hk Hd. lia.
  - intros HF. exfalso. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_1 : p096_count_up_to_entail_wit_3_1.
Proof.
  pre_process.
  Exists result_2.
  entailer!.
  replace (j - 0) with j in H, H0 by lia.
  assert (Hpos : 2 <= Znth j result_2 0).
  { eapply znth_pos_2; eauto. lia. }
  rewrite Z.quot_div_nonneg in H0 by lia.
  rewrite Z.rem_mod_nonneg in H by lia.
  unfold prime_test_state.
  split; [lia | split; [lia | split]].
  - intros Hnz; lia.
  - intros _. exists j. split; [lia | split; [exact H0 | exact H]].
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_2 : p096_count_up_to_entail_wit_3_2.
Proof.
  pre_process.
  Exists result_2.
  entailer!.
  unfold prime_test_state in H16.
  destruct H16 as [Hj0 [Hisp [Hp Hzero]]].
  replace (j - 0) with j in H, H0 by lia.
  unfold prime_test_state.
  split; [lia | split; [lia | split]].
  - intros Hnz k Hkr Hd.
    assert (Hpos : 2 <= Znth j result_2 0).
    { eapply znth_pos_2; eauto. lia. }
    destruct (Z.eq_dec k j) as [Hkj | Hkj].
    + subst k. rewrite <- Z.rem_mod_nonneg by lia. exact H.
    + assert (Hk : 0 <= k < j) by lia.
      apply Hp; auto.
  - intros Hzr. apply Hzero in Hzr. destruct Hzr as [k [Hkr [Hd Hk]]].
    exists k. split; [lia | split; [exact Hd | exact Hk]].
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_1 : p096_count_up_to_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hnil: result_2 = nil).
  { destruct result_2. reflexivity. exfalso. rewrite Zlength_cons in H7. pose proof (Zlength_nonneg result_2). lia. }
  subst result_2.
  assert (Hi : i = 2).
  { unfold count_up_to_state in H10.
    destruct H10 as [_ [_ [_ [Hall _]]]].
    specialize (Hall 2). simpl in Hall.
    destruct (Z.eq_dec i 2). exact e.
    exfalso. apply Hall; try lia. apply prime_2. }
  subst i.
  Exists (cons 2 nil).
  simpl.
  entailer!.
  - unfold count_up_to_state.
    split; [lia | split; [|split; [|split; [|split]]]].
    + rewrite Zlength_cons, Zlength_nil. lia.
    + intros q [Hq | Hq]; subst; try contradiction. split; [lia | apply prime_2].
    + intros q Hq Hpp. assert (q = 2 \/ q <> 2) by lia. destruct H11 as [|]; subst.
      * left. reflexivity.
      * exfalso. assert (q = 2) by lia. contradiction.
    + repeat constructor.
    + apply NoDup_cons; [intros HF; inversion HF | apply NoDup_nil].
  - rewrite Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_2 : p096_count_up_to_entail_wit_4_2.
Proof.
  pre_process.
  Exists (result_2 ++ i :: nil).
  unfold prime_test_state in H15.
  destruct H15 as [Hj0 [Hisp_r [Hpos_test _]]].
  specialize (Hpos_test H16).
  replace (j - 0) with j in H by lia.
  assert (Hpos : 2 <= Znth j result_2 0).
  { eapply znth_pos_2; eauto. lia. }
  rewrite Z.quot_div_nonneg in H by lia.
  assert (Hpr : prime i).
  { apply prime_i_from_test_partial with (result_2 := result_2) (j := j).
    - lia.
    - exact H14.
    - lia.
    - exact H.
    - intros k Hk Hkk.
      apply Hpos_test; auto. }
  entailer!.
  - apply count_up_to_state_extend_prime; auto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_3 : p096_count_up_to_entail_wit_4_3.
Proof.
  pre_process.
  Exists (result_2 ++ i :: nil).
  unfold prime_test_state in H14.
  destruct H14 as [Hj0 [Hisp_r [Hpos_test _]]].
  specialize (Hpos_test H15).
  assert (Hpr : prime i).
  { apply prime_i_from_test_full with (result_2 := result_2).
    - lia.
    - exact H13.
    - intros k Hk Hkk. apply Hpos_test; auto. lia. }
  entailer!.
  - apply count_up_to_state_extend_prime; auto; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_4 : p096_count_up_to_entail_wit_4_4.
Proof.
  pre_process.
  Exists result_2.
  unfold prime_test_state in H15.
  destruct H15 as [Hj0 [Hisp_r [_ Hzero]]].
  specialize (Hzero H16).
  destruct Hzero as [k [Hkr [Hdiv Hmd]]].
  assert (Hpos : 2 <= Znth k result_2 0).
  { eapply znth_pos_2; eauto. lia. }
  assert (Hnp : ~ prime i).
  { intros Hpi.
    assert (Hkprime : prime (Znth k result_2 0)).
    { unfold count_up_to_state in H14. destruct H14 as [_ [_ [Hbnd _]]].
      apply Hbnd. apply Znth_In_aux; lia. }
    assert (Hdiv2 : (Znth k result_2 0 | i)).
    { apply Zmod_divide; [lia | exact Hmd]. }
    pose proof (prime_div_prime _ _ Hkprime Hpi Hdiv2) as Heq.
    unfold count_up_to_state in H14. destruct H14 as [_ [_ [Hbnd _]]].
    assert (HI : In (Znth k result_2 0) result_2) by (apply Znth_In_aux; lia).
    apply Hbnd in HI. lia. }
  entailer!.
  apply count_up_to_state_extend_composite; auto; lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_5 : p096_count_up_to_entail_wit_4_5.
Proof.
  pre_process.
  Exists result_2.
  unfold prime_test_state in H14.
  destruct H14 as [Hj0 [Hisp [_ Hzero]]].
  specialize (Hzero H15).
  destruct Hzero as [k [Hkr [Hdiv Hmd]]].
  assert (Hpos : 2 <= Znth k result_2 0).
  { eapply znth_pos_2; eauto. lia. }
  assert (Hnp : ~ prime i).
  { intros Hpi.
    assert (Hkprime : prime (Znth k result_2 0)).
    { unfold count_up_to_state in H13. destruct H13 as [_ [_ [Hbnd _]]].
      apply Hbnd. apply Znth_In_aux; lia. }
    assert (Hdiv2 : (Znth k result_2 0 | i)).
    { apply Zmod_divide; [lia | exact Hmd]. }
    pose proof (prime_div_prime _ _ Hkprime Hpi Hdiv2) as Heq.
    unfold count_up_to_state in H13. destruct H13 as [_ [_ [Hbnd _]]].
    assert (HI : In (Znth k result_2 0) result_2) by (apply Znth_In_aux; lia).
    apply Hbnd in HI. lia. }
  entailer!.
  apply count_up_to_state_extend_composite; auto; lia.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Proof.
  pre_process.
  Exists retval_2 (@nil Z) 0.
  rewrite (IntArray.seg_empty retval_2 0 0).
  sep_apply IntArray.undef_full_to_undef_seg.
  entailer!.
  unfold problem_96_spec.
  split; [lia |].
  split.
  { intros p Hp. inversion Hp. }
  split.
  { intros p Hp Hpp. lia. }
  split; constructor.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_2 : p096_count_up_to_return_wit_2.
Proof.
  pre_process.
  Exists data_2 result output_size_2.
  entailer!.
  unfold problem_96_spec.
  unfold count_up_to_state in H9.
  destruct H9 as [_ [_ [Hbnd [Hall [Hs Hnd]]]]].
  assert (Hi_eq : i = n_pre) by lia.
  subst i.
  split; [lia |].
  split.
  { intros p Hp. apply Hbnd in Hp. split; [lia | intuition]. }
  split; [exact Hall | split; auto].
Qed.
