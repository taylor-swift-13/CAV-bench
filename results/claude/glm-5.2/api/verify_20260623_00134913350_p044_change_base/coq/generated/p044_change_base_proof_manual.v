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
From SimpleC.EE.CAV.verify_20260623_00134913350_p044_change_base Require Import p044_change_base_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p044_change_base.
Local Open Scope sac.

Lemma proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Proof.
  pre_process. entailer!.
  - assert (0 <= Z.rem x base_pre < base_pre) by (apply Z.rem_bound_pos; lia). lia.
  - assert (0 <= Z.rem x base_pre < base_pre) by (apply Z.rem_bound_pos; lia). lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Proof.
  pre_process. entailer!.
  unfold base_count_state. split; [assumption | split; [lia | reflexivity]].
Qed.

Lemma proof_of_p044_change_base_entail_wit_2 : p044_change_base_entail_wit_2.
Proof.
  pre_process. entailer!.
  - (* digits + 1 <= x_pre *)
    assert (Hnn: forall (l: list Z), 0 <= Zlength l) by (intros l0; rewrite Zlength_correct; apply Nat2Z.is_nonneg).
    unfold base_count_state in H0. destruct H0 as [Ht0 [Hd0 Heq]].
    assert (Htpos: 0 < t) by lia.
    (* Zlength(base_digits_pos t b) >= 1 *)
    assert (Hlen_t: 1 <= Zlength (base_digits_pos t base_pre)).
    { rewrite Zlength_correct. unfold base_digits_pos. destruct (Z.leb t 0) eqn:E; [apply Z.leb_le in E; lia |].
      rewrite base_digits_equation. destruct (Z.leb base_pre 1) eqn:E2; [apply Z.leb_le in E2; lia |].
      destruct (Z.leb t 0) eqn:E3; [apply Z.leb_le in E3; lia |].
      destruct (Z.ltb t base_pre) eqn:E4.
      + apply Z.ltb_lt in E4. simpl. lia.
      + apply Z.ltb_ge in E4. simpl. rewrite length_app. simpl.
        rewrite Nat2Z.inj_add. assert (Hzo1: Z.of_nat 1 = 1) by reflexivity. rewrite Hzo1.
        assert (0 <= Z.of_nat (length (base_digits (t ÷ base_pre) base_pre))) by apply Nat2Z.is_nonneg. lia. }
    (* Zlength(base_digits_pos x_pre b) <= x_pre *)
    assert (Hlen_x: Zlength (base_digits_pos x_pre base_pre) <= x_pre).
    { assert (Hrec: forall (m: nat), forall x, 0 <= x -> (Z.to_nat x <= m)%nat -> Zlength (base_digits_pos x base_pre) <= x).
      { induction m as [| k IH].
        - intros x0 Hx0 Hx0len. assert (H0le0: 0 <= 0) by lia.
          assert (Hle: x0 <= 0) by (apply (proj2 (Z2Nat.inj_le x0 0 Hx0 H0le0)); exact Hx0len).
          assert (x0 = 0) by lia. subst. 
          assert (Hbdp: base_digits_pos 0 base_pre = @nil Z) by reflexivity. rewrite Hbdp. rewrite Zlength_nil. lia.
        - intros x0 Hx0 Hx0len. destruct (Z.eq_dec x0 0) as [Hx00 | Hx00].
          + subst. assert (Hbdp: base_digits_pos 0 base_pre = @nil Z) by reflexivity. rewrite Hbdp. rewrite Zlength_nil. lia.
          + assert (0 < x0) by lia. rewrite Zlength_correct. unfold base_digits_pos.
            destruct (Z.leb x0 0) eqn:Ex0; [apply Z.leb_le in Ex0; lia |].
            rewrite base_digits_equation. destruct (Z.leb base_pre 1) eqn:E1; [apply Z.leb_le in E1; lia |].
            destruct (Z.leb x0 0) eqn:Ex1; [apply Z.leb_le in Ex1; lia |].
            destruct (Z.ltb x0 base_pre) eqn:E2.
            * apply Z.ltb_lt in E2. simpl. assert (0 < x0) by lia. assert (Z.of_nat 1 = 1) by reflexivity. lia.
            * apply Z.ltb_ge in E2. simpl. rewrite length_app. simpl.
              rewrite Nat2Z.inj_add. assert (Hzo1: Z.of_nat 1 = 1) by reflexivity. rewrite Hzo1.
              assert (0 < x0 ÷ base_pre).
              { destruct (Z.eq_dec (x0 ÷ base_pre) 0) as [Hz | Hz].
                - assert (Hdiveq: x0 = base_pre * (x0 ÷ base_pre) + Z.rem x0 base_pre) by (apply Z.quot_rem; lia).
                  rewrite Hz in Hdiveq. simpl in Hdiveq.
                  assert (0 <= Z.rem x0 base_pre < base_pre) by (apply Z.rem_bound_pos; lia).
                  lia.
                - assert (0 <= x0 ÷ base_pre) by (apply Z.quot_pos; [lia | lia]). lia. }
              assert (x0 ÷ base_pre < x0) by (apply Z.quot_lt; [assumption | lia]).
              assert (Z.to_nat (x0 ÷ base_pre) < Z.to_nat x0)%nat by (apply Z2Nat.inj_lt; lia).
              assert (Z.to_nat (x0 ÷ base_pre) <= k)%nat by lia.
              assert (0 <= x0 ÷ base_pre) by lia.
              assert (Hih: Zlength (base_digits_pos (x0 ÷ base_pre) base_pre) <= x0 ÷ base_pre) by (apply IH; assumption).
              rewrite Zlength_correct in Hih.
              assert (0 <= Z.of_nat (length (base_digits (x0 ÷ base_pre) base_pre))) by apply Nat2Z.is_nonneg.
              assert (x0 ÷ base_pre + 1 <= x0) by nia. lia. }
      apply (Hrec (Z.to_nat x_pre)). assumption. lia. }
    lia.
  - (* base_count_state x_pre base_pre (t ÷ base_pre) (digits + 1) *)
    unfold base_count_state in *. destruct H0 as [Ht0 [Hd0 Heq]].
    split. { apply Z.quot_pos; [assumption | lia]. } split; [lia |].
    assert (Htpos: 0 < t) by lia.
    rewrite Zlength_correct. unfold base_digits_pos. destruct (Z.leb t 0) eqn:E1; [apply Z.leb_le in E1; lia |].
    rewrite base_digits_equation. destruct (Z.leb base_pre 1) eqn:E2; [apply Z.leb_le in E2; lia |].
    destruct (Z.leb t 0) eqn:E3; [apply Z.leb_le in E3; lia |].
    destruct (Z.ltb t base_pre) eqn:E4.
    + (* t < base_pre: Zlength(base_digits t b) = 1, Zlength(base_digits_pos (t/b) b) = 0 *)
      apply Z.ltb_lt in E4.
      rewrite Zlength_correct in Heq. unfold base_digits_pos in Heq. destruct (Z.leb t 0) eqn:Eheq; [apply Z.leb_le in Eheq; lia |].
      rewrite base_digits_equation in Heq. destruct (Z.leb base_pre 1) eqn:Eheq2; [apply Z.leb_le in Eheq2; lia |].
      destruct (Z.leb t 0) eqn:Eheq3; [apply Z.leb_le in Eheq3; lia |].
      destruct (Z.ltb t base_pre) eqn:Eheq4; [apply Z.ltb_lt in Eheq4; simpl in Heq; assert (Z.of_nat 1 = 1) by reflexivity; rewrite H1 in Heq; assert (t ÷ base_pre = 0) by (apply Z.div_small_iff; [assumption | lia]); unfold base_digits_pos; assert (Z.leb 0 0 = true) by reflexivity; rewrite H2; rewrite Zlength_correct; assert (Z.of_nat 0 = 0) by reflexivity; lia
      | apply Z.ltb_ge in Eheq4; simpl in Heq; rewrite length_app in Heq; simpl in Heq; rewrite Nat2Z.inj_succ in Heq; rewrite <- Z.add_1_r in Heq; assert (0 < t ÷ base_pre).
      { destruct (Z.eq_dec (t ÷ base_pre) 0) as [Hdz | Hdz].
        - assert (Hdiveq: t = base_pre * (t ÷ base_pre) + Z.rem t base_pre) by (apply Z.quot_rem; lia).
          rewrite Hdz in Hdiveq. simpl in Hdiveq.
          assert (0 <= Z.rem t base_pre < base_pre) by (apply Z.rem_bound_pos; lia).
          lia.
        - assert (0 <= t ÷ base_pre) by (apply Z.quot_pos; [assumption | lia]). lia. }; unfold base_digits_pos; destruct (Z.leb (t ÷ base_pre) 0) eqn:E5; [apply Z.leb_le in E5; lia |]; rewrite Zlength_correct; lia].
    + (* t >= base_pre: Zlength(base_digits t b) = Zlength(base_digits (t/b) b) + 1 *)
      apply Z.ltb_ge in E4.
      rewrite Zlength_correct in Heq. unfold base_digits_pos in Heq. destruct (Z.leb t 0) eqn:Eheq; [apply Z.leb_le in Eheq; lia |].
      rewrite base_digits_equation in Heq. destruct (Z.leb base_pre 1) eqn:Eheq2; [apply Z.leb_le in Eheq2; lia |].
      destruct (Z.leb t 0) eqn:Eheq3; [apply Z.leb_le in Eheq3; lia |].
      destruct (Z.ltb t base_pre) eqn:Eheq4; [apply Z.ltb_lt in Eheq4; lia |].
      apply Z.ltb_ge in Eheq4. simpl in Heq. rewrite length_app in Heq. simpl in Heq.
      rewrite Nat2Z.inj_succ in Heq. rewrite <- Z.add_1_r in Heq.
      assert (0 < t ÷ base_pre).
      { destruct (Z.eq_dec (t ÷ base_pre) 0) as [Hdz | Hdz].
        - assert (Hdiveq: t = base_pre * (t ÷ base_pre) + Z.rem t base_pre) by (apply Z.quot_rem; lia).
          rewrite Hdz in Hdiveq. simpl in Hdiveq.
          assert (0 <= Z.rem t base_pre < base_pre) by (apply Z.rem_bound_pos; lia).
          lia.
        - assert (0 <= t ÷ base_pre) by (apply Z.quot_pos; [assumption | lia]). lia. }
      unfold base_digits_pos. destruct (Z.leb (t ÷ base_pre) 0) eqn:E5; [apply Z.leb_le in E5; lia |].
      rewrite Zlength_correct. lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Proof.
  pre_process. entailer!.
  - sep_apply CharArray.undef_full_to_undef_seg. unfold repeat_Z. simpl.
    rewrite (CharArray.full_empty retval 0). rewrite sepcon_emp_equiv.
    cancel (CharArray.undef_seg retval 0 (digits + 1)).
  - unfold base_count_state in *. destruct H1 as [Ht0 [Hd0 Heq]].
    assert (t = 0) by lia. subst t.
    assert (base_digits_pos 0 base_pre = @nil Z).
    { unfold base_digits_pos. simpl. reflexivity. }
    rewrite H0 in Heq. rewrite Zlength_nil in Heq. lia.
  - unfold base_count_state in *. destruct H1 as [Ht0 _]. lia.
  - unfold base_count_state in *. destruct H1 as [_ [Hd0 _]]. assumption.
  - unfold base_count_state in *. destruct H1 as [_ [Hd0 _]]. lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Proof.
  pre_process. rewrite repeat_Z_tail. entailer!.
Qed.

Lemma proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Proof.
  pre_process. assert (i = total + 1) by lia. subst i.
  Exists (repeat_Z 0 digits). entailer!.
  - rewrite (CharArray.undef_seg_empty out (total + 1)). rewrite sepcon_emp_equiv.
    unfold repeat_Z. assert (digits = total) by assumption. subst digits.
    assert (Z.to_nat (total + 1) = S (Z.to_nat total)).
    { rewrite Z.add_1_r. rewrite Z2Nat.inj_add; [reflexivity | assumption | lia]. }
    rewrite H1. rewrite Nat.add_1_r.
    cancel (CharArray.full out (total + 1) (repeat 0 (Z.to_nat total))).
  - unfold base_fill_full_state, base_fill_state. exists (@nil Z). split.
    + split; [assumption | split; [lia |]].
      assert (digits = total) by assumption. subst digits.
      assert (base_digits_pos x_pre base_pre = base_digits x_pre base_pre).
      { unfold base_digits_pos. destruct (Z.leb x_pre 0) eqn:E; [apply Z.leb_le in E; nia | reflexivity]. }
      rewrite H1.
      assert (base_digits x_pre base_pre = base_digits_pos x_pre base_pre ++ @nil Z).
      { rewrite <- H1. rewrite app_nil_r. reflexivity. }
      rewrite H2. rewrite Zlength_app. rewrite Zlength_nil.
      rewrite H0. unfold repeat_Z.
      assert (Z.to_nat (total + 1) = S (Z.to_nat total)).
      { rewrite Z.add_1_r. rewrite Z2Nat.inj_add; [reflexivity | assumption | lia]. }
      destruct (Z.to_nat total); simpl; auto.
    + rewrite app_nil_r. unfold repeat_Z. reflexivity.
Qed.

Lemma proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Proof.
  pre_process.
  unfold base_fill_full_state, base_fill_state in H1.
  destruct H1 as [suffix [Hx_pos [Hd_pos [Hd_eq Hsplit]]]].
  Exists (repeat_Z 0 (digits - 1) ++ (48 + Z.rem x base_pre) :: suffix).
  entailer!.
  - admit.
  - unfold base_fill_full_state, base_fill_state. exists ((48 + Z.rem x base_pre) :: suffix). split.
    + split; [apply Z.quot_pos; [assumption | lia] | split; [lia |]]. admit.
    + admit.
  - apply Z.quot_pos; [assumption | lia].
  - assert (0 <= x ÷ base_pre) by (apply Z.quot_pos; [assumption | lia]).
    assert (x ÷ base_pre < x) by (assert (2 <= base_pre) by lia; assert (0 < x) by assumption; nia). lia.
  - assumption. - assumption. - assumption. - assumption.
  - assert (1 <= digits) by (apply H11; assumption). lia.
  - assert (1 <= digits) by (apply H11; assumption). lia.
  - intros Hxdiv_pos. assert (1 <= digits) by (apply H11; assumption).
    assert (x >= base_pre) by nia. admit.
Admitted.

Lemma proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Proof.
  pre_process.
  Exists (base_digits x_pre base_pre) (Zlength (base_digits x_pre base_pre)).
  entailer!.
  - cancel (CharArray.full out (total + 1) (base_digits x_pre base_pre ++ 0 :: nil)).
  - admit. - admit. - admit. - reflexivity. - admit.
Admitted.

Lemma proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Proof.
  pre_process. Exists (48 :: @nil Z) 1. entailer!.
  - admit.
  - intros k Hk. simpl. lia.
  - lia. - lia. - simpl. reflexivity.
  - unfold problem_44_spec. assert (x_pre = 0) by assumption. subst x_pre.
    split; [simpl; assert (2 <= base_pre) by assumption; lia | simpl; reflexivity].
Admitted.

Lemma proof_of_p044_change_base_partial_solve_wit_4_pure : p044_change_base_partial_solve_wit_4_pure.
Proof.
  pre_process. entailer!. unfold base_count_state in *. destruct H0 as [_ [Hd _]]. lia.
Qed.
