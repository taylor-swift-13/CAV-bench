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
From SimpleC.EE.CAV.verify_20260625_08424427628_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

(* ===== is_pal_safety_wit_3 ===== *)
Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process. unfold pal_reverse_loop_state in H2.
  destruct H2 as [_ [fuel [[Htge0 Htlex0] [Hfr [Htpow Hrev]]]]].
  destruct Hfr as [[Hf4 Hr4] | [[Hf3 Hr3] | [[Hf2 Hr2] | [[Hf1 Hr1] | [Hf0 Hr0]]]]].
  - subst r. split_pures.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
  - split_pures.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
  - split_pures.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
  - split_pures.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
    + dump_pre_spatial. assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia). lia.
  - exfalso. subst fuel. assert (t < 1) by (replace (10 ^ Z.of_nat 0%nat) with 1 by reflexivity; exact Htpow). lia.
Qed.

(* ===== is_pal_safety_wit_5 ===== *)
Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process. unfold pal_reverse_loop_state in H2.
  destruct H2 as [_ [fuel [[Htge0 Htlex0] [Hfr [Htpow Hrev]]]]].
  destruct Hfr as [[Hf4 Hr4] | [[Hf3 Hr3] | [[Hf2 Hr2] | [[Hf1 Hr1] | [Hf0 Hr0]]]]].
  - subst r. split_pures. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
  - split_pures. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
  - split_pures. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
  - split_pures. + dump_pre_spatial. lia. + dump_pre_spatial. lia.
  - exfalso. subst fuel. assert (t < 1) by (replace (10 ^ Z.of_nat 0%nat) with 1 by reflexivity; exact Htpow). lia.
Qed.

(* ===== is_pal_entail_wit_1 ===== *)
Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process. subst x_pre. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. unfold pal_reverse_loop_state.
      split; [lia |]. exists 4%nat.
      intuition; try lia; try (left; reflexivity); try reflexivity.
Qed.

(* ===== is_pal_entail_wit_2 ===== *)
Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. unfold pal_reverse_loop_state in H2.
      destruct H2 as [_ [fuel [[Htge0 Htlex0] [Hfr [Htpow Hrev]]]]].
      unfold pal_reverse_loop_state. split; [lia |].
      assert (Hgt : (t >? 0)%Z = true) by (apply Z.gtb_lt; lia).
      assert (H10 : 0 < 10) by lia.
      assert (Hmod : 0 <= t % 10 < 10) by exact (Z.rem_bound_pos t 10 Htge0 H10).
      assert (Hdiv : 0 <= t ÷ 10) by exact (Z.quot_pos t 10 Htge0 H10).
      assert (Hdiv_le : t ÷ 10 <= t) by (rewrite zdiv_equiv by lia; apply Z.div_le_upper_bound; lia).
      destruct Hfr as [[Hf4 Hr4] | [[Hf3 Hr3] | [[Hf2 Hr2] | [[Hf1 Hr1] | [Hf0 Hr0]]]]].
      * subst r. subst fuel. exists 3%nat.
        assert (Hstep : forall n, reverse_digits_loop (S n) t 0 = reverse_digits_loop n (t ÷ 10) (0 * 10 + t % 10)).
        { intro n. change (reverse_digits_loop (S n) t 0) with (if (t >? 0)%Z then reverse_digits_loop n (t / 10) (0 * 10 + t mod 10) else 0).
          rewrite Hgt. rewrite (Z.rem_mod_nonneg t 10) by lia. rewrite zdiv_equiv by lia. reflexivity. }
        split; [lia |]. split.
        { right; left. split; [reflexivity | assert (Heq : 0 * 10 + t % 10 = t % 10) by ring; rewrite Heq; lia]. }
        split.
        { rewrite zdiv_equiv by lia. apply Z.div_lt_upper_bound; lia. }
        rewrite <- (Hstep 3%nat). exact Hrev.
      * subst fuel. exists 2%nat.
        assert (Hstep : forall n, reverse_digits_loop (S n) t r = reverse_digits_loop n (t ÷ 10) (r * 10 + t % 10)).
        { intro n. change (reverse_digits_loop (S n) t r) with (if (t >? 0)%Z then reverse_digits_loop n (t / 10) (r * 10 + t mod 10) else r).
          rewrite Hgt. rewrite (Z.rem_mod_nonneg t 10) by lia. rewrite zdiv_equiv by lia. reflexivity. }
        split; [lia |]. split.
        { right; right; left. split; [reflexivity | lia]. }
        split.
        { rewrite zdiv_equiv by lia. apply Z.div_lt_upper_bound; lia. }
        rewrite <- (Hstep 2%nat). exact Hrev.
      * subst fuel. exists 1%nat.
        assert (Hstep : forall n, reverse_digits_loop (S n) t r = reverse_digits_loop n (t ÷ 10) (r * 10 + t % 10)).
        { intro n. change (reverse_digits_loop (S n) t r) with (if (t >? 0)%Z then reverse_digits_loop n (t / 10) (r * 10 + t mod 10) else r).
          rewrite Hgt. rewrite (Z.rem_mod_nonneg t 10) by lia. rewrite zdiv_equiv by lia. reflexivity. }
        split; [lia |]. split.
        { right; right; right; left. split; [reflexivity | lia]. }
        split.
        { rewrite zdiv_equiv by lia. apply Z.div_lt_upper_bound; lia. }
        rewrite <- (Hstep 1%nat). exact Hrev.
      * subst fuel. exists 0%nat.
        assert (Hstep : forall n, reverse_digits_loop (S n) t r = reverse_digits_loop n (t ÷ 10) (r * 10 + t % 10)).
        { intro n. change (reverse_digits_loop (S n) t r) with (if (t >? 0)%Z then reverse_digits_loop n (t / 10) (r * 10 + t mod 10) else r).
          rewrite Hgt. rewrite (Z.rem_mod_nonneg t 10) by lia. rewrite zdiv_equiv by lia. reflexivity. }
        split; [lia |]. split.
        { right; right; right; right. split; [reflexivity | lia]. }
        split.
        { rewrite zdiv_equiv by lia. apply Z.div_lt_upper_bound; lia. }
        rewrite <- (Hstep 0%nat). exact Hrev.
      * exfalso. subst fuel. assert (t < 1) by (replace (10 ^ Z.of_nat 0%nat) with 1 by reflexivity; exact Htpow). lia.
Qed.

(* ===== is_pal_return_wit_1 ===== *)
Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - dump_pre_spatial.
    unfold pal_reverse_loop_state in H3.
    destruct H3 as [_ [fuel [Htrange [Hfr [Htpow Hrev]]]]].
    assert (Ht0 : t = 0) by lia. subst t.
    assert (Hrdl : reverse_digits_loop fuel 0 r = r).
    { destruct fuel; simpl; reflexivity. }
    rewrite Hrdl in Hrev. subst r.
    unfold is_pal_model, is_palindrome.
    destruct (x0 <=? 0)%Z eqn:E.
    + apply Z.leb_le in E. lia.
    + rewrite <- Hrev. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

(* ===== is_pal_return_wit_2 ===== *)
Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - dump_pre_spatial.
    unfold pal_reverse_loop_state in H3.
    destruct H3 as [_ [fuel [Htrange [Hfr [Htpow Hrev]]]]].
    assert (Ht0 : t = 0) by lia. subst t.
    assert (Hrdl : reverse_digits_loop fuel 0 r = r).
    { destruct fuel; simpl; reflexivity. }
    rewrite Hrdl in Hrev.
    unfold is_pal_model, is_palindrome.
    destruct (x0 <=? 0)%Z eqn:E.
    + apply Z.leb_le in E. lia.
    + rewrite <- Hrev. simpl. destruct (r =? x0)%Z eqn:E0.
      * apply Z.eqb_eq in E0. exfalso. lia.
      * reflexivity.
Qed.

(* ===== p107_safety_wit_7 ===== *)

(* ===== p107_safety_wit_7 ===== *)
Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof.
  pre_process.
  assert (Hbound : forall k : nat, 0 <= count_odd_pal_upto_nat k <= Z.of_nat k).
  { induction k; simpl; [lia | destruct (andb _ _); lia]. }
  split_pures.
  + dump_pre_spatial. unfold pal_count_prefix in H8.
    destruct H8 as [_ [_ Heq_odd]].
    assert (Hco : count_odd_pal_upto (i - 1) = count_odd_pal_upto_nat (Z.to_nat (i - 1))) by reflexivity.
    rewrite Hco in Heq_odd.
    pose proof (Hbound (Z.to_nat (i - 1))) as Hb. rewrite Z2Nat.id in Hb by lia.
    rewrite <- Heq_odd in Hb. lia.
  + dump_pre_spatial. unfold pal_count_prefix in H8.
    destruct H8 as [_ [_ Heq_odd]].
    assert (Hco : count_odd_pal_upto (i - 1) = count_odd_pal_upto_nat (Z.to_nat (i - 1))) by reflexivity.
    rewrite Hco in Heq_odd.
    pose proof (Hbound (Z.to_nat (i - 1))) as Hb. rewrite Z2Nat.id in Hb by lia.
    rewrite <- Heq_odd in Hb. lia.
Qed.

(* ===== p107_safety_wit_23 ===== *)
Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof.
  pre_process.
  assert (Hbound : forall k : nat, 0 <= count_even_pal_upto_nat k <= Z.of_nat k).
  { induction k; simpl; [lia | destruct (andb _ _); lia]. }
  split_pures.
  + dump_pre_spatial. unfold pal_count_prefix in H11.
    destruct H11 as [_ [Heq_even _]].
    assert (Hce : count_even_pal_upto (i - 1) = count_even_pal_upto_nat (Z.to_nat (i - 1))) by reflexivity.
    rewrite Hce in Heq_even.
    pose proof (Hbound (Z.to_nat (i - 1))) as Hb. rewrite Z2Nat.id in Hb by lia.
    rewrite <- Heq_even in Hb. lia.
  + dump_pre_spatial. unfold pal_count_prefix in H11.
    destruct H11 as [_ [Heq_even _]].
    assert (Hce : count_even_pal_upto (i - 1) = count_even_pal_upto_nat (Z.to_nat (i - 1))) by reflexivity.
    rewrite Hce in Heq_even.
    pose proof (Hbound (Z.to_nat (i - 1))) as Hb. rewrite Z2Nat.id in Hb by lia.
    rewrite <- Heq_even in Hb. lia.
Qed.

(* ===== p107_entail_wit_1 ===== *)
Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process. subst n_pre. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. unfold pal_count_prefix.
      split; [lia |]. split.
      { unfold count_even_pal_upto. simpl. reflexivity. }
      { unfold count_odd_pal_upto. simpl. reflexivity. }
Qed.

(* ===== p107_entail_wit_3_1 ===== *)
Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      match goal with H : pal_count_prefix _ _ _ _ |- _ => unfold pal_count_prefix in H end.
      destruct H as [Hk [Heq_even Heq_odd]]. split; [lia |]. split.
      { subst num2.
        assert (Hi_pos : 0 <= i - 1) by lia.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_even_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H1.
        assert (Hpal : is_palindrome i = true).
        { destruct (is_palindrome i) eqn:E; [reflexivity | assert (is_pal_model i = 0) by (unfold is_pal_model; rewrite E; reflexivity); lia]. }
        rewrite Hpal.
        assert (Heven : is_even i = true).
        { unfold is_even. apply Z.eqb_eq. rewrite <- (Z.rem_mod_nonneg i 2). exact H. lia. }
        rewrite Heven. simpl. rewrite <- Heq_even. lia. }
      { subst num1.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_odd_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H1.
        assert (Hpal : is_palindrome i = true).
        { destruct (is_palindrome i) eqn:E; [reflexivity | assert (is_pal_model i = 0) by (unfold is_pal_model; rewrite E; reflexivity); lia]. }
        rewrite Hpal.
        assert (Heven : is_even i = true).
        { unfold is_even. apply Z.eqb_eq. rewrite <- (Z.rem_mod_nonneg i 2). exact H. lia. }
        rewrite Heven. simpl. rewrite <- Heq_odd. lia. }
Qed.

(* ===== p107_entail_wit_3_2 ===== *)
Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      match goal with H : pal_count_prefix _ _ _ _ |- _ => unfold pal_count_prefix in H end.
      destruct H as [Hk [Heq_even Heq_odd]]. split; [lia |]. split.
      { subst num2.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_even_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H3.
        assert (Hpal : is_palindrome i = false).
        { destruct (is_palindrome i) eqn:E; [assert (is_pal_model i = 1) by (unfold is_pal_model; rewrite E; reflexivity); lia | reflexivity]. }
        rewrite Hpal. simpl. rewrite <- Heq_even. lia. }
      { subst num1.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_odd_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H3.
        assert (Hpal : is_palindrome i = false).
        { destruct (is_palindrome i) eqn:E; [assert (is_pal_model i = 1) by (unfold is_pal_model; rewrite E; reflexivity); lia | reflexivity]. }
        rewrite Hpal. simpl. rewrite <- Heq_odd. lia. }
Qed.

(* ===== p107_entail_wit_3_3 ===== *)
Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      match goal with H : pal_count_prefix _ _ _ _ |- _ => unfold pal_count_prefix in H end.
      destruct H as [Hk [Heq_even Heq_odd]]. split; [lia |]. split; [subst num2; lia | subst num1; lia].
Qed.

(* ===== p107_entail_wit_3_4 ===== *)
Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process. split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      match goal with H : pal_count_prefix _ _ _ _ |- _ => unfold pal_count_prefix in H end.
      destruct H as [Hk [Heq_even Heq_odd]]. split; [lia |]. split.
      { subst num2.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_even_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H4.
        assert (Hpal : is_palindrome i = true).
        { destruct (is_palindrome i) eqn:E; [reflexivity | assert (is_pal_model i = 0) by (unfold is_pal_model; rewrite E; reflexivity); lia]. }
        rewrite Hpal.
        assert (Heven : is_even i = false).
        { unfold is_even. apply Z.eqb_neq.
          assert (Hmod : 0 <= i % 2 < 2) by (apply Z.rem_bound_pos; lia).
          assert (Hrem_mod : i mod 2 = i % 2) by (apply Z.rem_mod_nonneg; lia).
          rewrite <- H. intro Heq. assert (i % 2 = 0) by (rewrite <- H; exact Heq). lia. }
        rewrite Heven. simpl. rewrite <- Heq_even. lia. }
      { subst num1.
        assert (Hzn : Z.to_nat i = S (Z.to_nat (i - 1))).
        { replace i with (Z.succ (i - 1)) by lia. apply Z2Nat.inj_succ. lia. }
        assert (Hiof : Z.of_nat (S (Z.to_nat (i - 1))) = i).
        { rewrite <- Hzn. apply Z2Nat.id. lia. }
        unfold count_odd_pal_upto. rewrite Hzn. simpl. rewrite Hiof.
        unfold is_pal_model in H4.
        assert (Hpal : is_palindrome i = true).
        { destruct (is_palindrome i) eqn:E; [reflexivity | assert (is_pal_model i = 0) by (unfold is_pal_model; rewrite E; reflexivity); lia]. }
        rewrite Hpal.
        assert (Heven : is_even i = false).
        { unfold is_even. apply Z.eqb_neq.
          assert (Hmod : 0 <= i % 2 < 2) by (apply Z.rem_bound_pos; lia).
          assert (Hrem_mod : i mod 2 = i % 2) by (apply Z.rem_mod_nonneg; lia).
          rewrite <- H. intro Heq. assert (i % 2 = 0) by (rewrite <- H; exact Heq). lia. }
        rewrite Heven. simpl. rewrite <- Heq_odd. lia. }
Qed.

(* ===== p107_return_wit_1 ===== *)
Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists retval. Exists (cons num2 (cons num1 nil)). Exists 2.
  split_pure_spatial.
  - normalize. entailer!.
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. match goal with H : retval <> 0 |- _ => exact H end.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial.
      unfold problem_107_spec.
      match goal with H : pal_count_prefix _ _ _ _ |- _ => unfold pal_count_prefix in H end.
      destruct H as [Hk [Heq_even Heq_odd]].
      assert (Hk_eq : k = n0) by lia. subst k.
      subst num2. subst num1.
      unfold count_even_pal_upto, count_odd_pal_upto. reflexivity.
Qed.
