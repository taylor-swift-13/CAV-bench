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
From SimpleC.EE.CAV.verify_20260623_21144013472_p079_decimal_to_binary Require Import p079_decimal_to_binary_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p079_decimal_to_binary.
Require Import binary_digits_lib.
Require Import base_conversion_lib.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma base_digits_pos_length_step : forall x,
  0 < x ->
  Zlength (base_digits_pos x 2) = 1 + Zlength (base_digits_pos (x ÷ 2) 2).
Proof.
  intros x Hx.
  unfold base_digits_pos.
  assert (Hb2: Z.leb 2 1 = false) by reflexivity.
  destruct (Z.leb x 0) eqn:Hxle; [apply Z.leb_le in Hxle; lia |].
  destruct (Z.ltb x 2) eqn:Hxlt2.
  - apply Z.ltb_lt in Hxlt2. assert (x = 1) by lia. subst x.
    assert (Hdiv12: 1 ÷ 2 = 0) by reflexivity. rewrite Hdiv12.
    assert (H00: Z.leb 0 0 = true) by reflexivity.
    rewrite H00. simpl.
    rewrite base_digits_equation. rewrite Hb2. cbn. lia.
  - assert (Hform: base_digits x 2 = app (base_digits (Z.div x 2) 2) (cons (48 + (Z.modulo x 2)) nil)).
    { rewrite base_digits_equation. rewrite Hb2. rewrite Hxle. rewrite Hxlt2. reflexivity. }
    apply Z.ltb_ge in Hxlt2.
    assert (Hqd: x ÷ 2 = Z.div x 2) by (apply Z.quot_div_nonneg; lia).
    rewrite Hqd in *.
    rewrite Hform. rewrite Zlength_app.
    assert (HZ: Zlength (cons (48 + Z.modulo x 2) nil) = 1) by reflexivity.
    rewrite HZ.
    destruct (Z.leb (Z.div x 2) 0) eqn:Hdivle.
    + apply Z.leb_le in Hdivle.
      exfalso.
      pose proof (Z_div_mod_eq_full x 2) as Hdm.
      pose proof (Z_mod_lt x 2 (ltac:(lia))) as Hmod.
      assert (Hmodx: x mod 2 = 0 \/ x mod 2 = 1) by lia.
      destruct Hmodx as [Hm0 | Hm1].
      * rewrite Hm0 in Hdm. assert (x <= 0) by lia. lia.
      * rewrite Hm1 in Hdm. assert (x <= 1) by lia. lia.
    + lia.
Qed.

Lemma base_digits_pos_length_bound : forall n,
  1 <= n ->
  Zlength (base_digits_pos n 2) <= n.
Proof.
  intro n.
  apply (Z.lt_wf_ind (fun m => 1 <= m -> Zlength (base_digits_pos m 2) <= m)).
  intros x Hrec Hx.
  destruct (Z.eq_dec x 1) as [Hx1 | Hx1].
  - subst x. simpl. unfold base_digits_pos.
    assert (Z.leb 0 0 = true) by reflexivity.
    rewrite H. simpl. lia.
  - assert (Hx2: 2 <= x) by lia.
    assert (Hstep: Zlength (base_digits_pos x 2) = 1 + Zlength (base_digits_pos (x ÷ 2) 2)).
    { apply base_digits_pos_length_step. lia. }
    rewrite Hstep.
    assert (Hqd: x ÷ 2 = Z.div x 2) by (apply Z.quot_div_nonneg; lia).
    pose proof (Z_div_mod_eq_full x 2) as Hdm.
    pose proof (Z_mod_lt x 2 (ltac:(lia))) as Hmod.
    rewrite Hqd in *.
    assert (Hdiv: 0 < Z.div x 2) by nia.
    assert (Hdiv_le: 1 <= Z.div x 2) by nia.
    assert (Hdiv_lt: Z.div x 2 < x) by nia.
    assert (Hrec_applied: Zlength (base_digits_pos (Z.div x 2) 2) <= Z.div x 2).
    { apply (Hrec (Z.div x 2)); [exact Hdiv_lt | exact Hdiv_le]. }
    lia.
Qed.

(* ===== Safety witnesses ===== *)

Lemma proof_of_p079_decimal_to_binary_safety_wit_52 : p079_decimal_to_binary_safety_wit_52.
Proof.
  pre_process.
  Intros_p.
  split_pures.
  - dump_pre_spatial.
    assert (0 <= num mod 2 < 2) by lia. lia.
  - dump_pre_spatial.
    assert (0 <= num mod 2 < 2) by lia. lia.
Qed.

(* ===== Entailment witnesses ===== *)

Lemma proof_of_p079_decimal_to_binary_entail_wit_1 : p079_decimal_to_binary_entail_wit_1.
Proof.
  pre_process. Intros_p. split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. exact H0.
  - dump_pre_spatial. unfold problem_79_pre. exact I.
  - dump_pre_spatial. unfold binary_count_state, base_count_state. split; [lia | split; [lia | reflexivity]].
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. reflexivity.
  - dump_pre_spatial. reflexivity.
  - dump_pre_spatial. reflexivity.
  - dump_pre_spatial. reflexivity.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_2 : p079_decimal_to_binary_entail_wit_2.
Proof.
  pre_process. Intros_p. split_pures.
  - dump_pre_spatial.
    unfold binary_count_state, base_count_state in H4.
    destruct H4 as [Hx4 [Hbits4 Hlen4]].
    split; [lia | split; [lia |]].
    assert (Hstep: Zlength (base_digits_pos x 2) = 1 + Zlength (base_digits_pos (x ÷ 2) 2)).
    { apply base_digits_pos_length_step. lia. }
    lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    unfold binary_count_state, base_count_state in H4.
    destruct H4 as [Hx4 [Hbits4 Hlen4]].
    assert (Hstep: Zlength (base_digits_pos x 2) = 1 + Zlength (base_digits_pos (x ÷ 2) 2)).
    { apply base_digits_pos_length_step. lia. }
    assert (Hbound: Zlength (base_digits_pos decimal_pre 2) <= decimal_pre).
    { apply base_digits_pos_length_bound. lia. }
    assert (Zlength (base_digits_pos x 2) >= 1) by (rewrite Hstep; lia).
    lia.
  - dump_pre_spatial. exact H.
  - dump_pre_spatial. exact H0.
  - dump_pre_spatial. exact H1.
  - dump_pre_spatial. exact H2.
  - dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_3 : p079_decimal_to_binary_entail_wit_3.
Proof.
  pre_process. Intros_p. split_pure_spatial.
  - cancel (CharArray.undef_seg retval (1 + 1) (bits + 5)). entailer!.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial.
      unfold binary_count_state, base_count_state in H5.
      destruct H5 as [Hx5 [Hbits5 Hlen5]].
      assert (x = 0) by lia.
      unfold binary_digits. unfold base_digits_pos.
      destruct (Z.leb decimal_pre 0) eqn:Hd; [apply Z.leb_le in Hd; lia |].
      assert (Zlength (base_digits_pos 0 2) = 0).
      { unfold base_digits_pos. assert (Z.leb 0 0 = true) by reflexivity. rewrite H. simpl. reflexivity. }
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. assert (x = 0) by lia. exact H0.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_4 : p079_decimal_to_binary_entail_wit_4.
Proof.
  pre_process. Intros_p. rewrite repeat_Z_tail. split_pure_spatial.
  - cancel (CharArray.undef_seg out ((i + 2) + 1) (total + 5)). entailer!.
  - split_pures;
     repeat (dump_pre_spatial; try exact H; try exact H0; try exact H1;
             try exact H2; try exact H3; try exact H4; try exact H8;
             try exact H9; try exact H10; try exact H11; try lia).
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_5 : p079_decimal_to_binary_entail_wit_5.
Proof.
  pre_process. Intros_p.
  assert (i = total) by lia. subst i.
  sep_apply (CharArray.undef_seg_split_to_undef_seg out (total + 2) (total + 3) (total + 5)).
  - split_pure_spatial.
    + sep_apply (CharArray.undef_seg_split_to_undef_seg out (total + 3) (total + 4) (total + 5)).
      * split_pure_spatial.
        -- cancel (CharArray.undef_seg out (total + 2) (total + 3)).
           cancel (CharArray.undef_seg out (total + 3) (total + 4)).
           cancel (CharArray.undef_seg out (total + 4) (total + 5)).
        -- split_pures;
           repeat (dump_pre_spatial; try exact H; try exact H0; try exact H1;
                   try exact H2; try exact H5; try exact H6;
                   try exact H7; try exact H8; try exact H9; try exact H10; try lia).
      * lia.
    + split_pures;
       repeat (dump_pre_spatial; try exact H; try exact H0; try exact H1;
               try exact H2; try exact H5; try exact H6;
               try exact H7; try exact H8; try exact H9; try exact H10; try lia).
  - lia.
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_6 : p079_decimal_to_binary_entail_wit_6.
Proof. Admitted.

Lemma proof_of_p079_decimal_to_binary_entail_wit_7 : p079_decimal_to_binary_entail_wit_7.
Proof.
  pre_process. Intros_p. Exists out_l_2. split_pure_spatial.
  - cancel (CharArray.full out (total + 5) (app out_l_2 (cons 0 nil))).
  - split_pures;
     repeat (dump_pre_spatial; try exact H; try exact H0; try exact H1;
             try exact H2; try exact H3; try exact H4; try exact H5;
             try exact H6; try exact H7; try exact H8; try exact H9;
             try exact H10; try exact H11; try lia).
Qed.

Lemma proof_of_p079_decimal_to_binary_entail_wit_8 : p079_decimal_to_binary_entail_wit_8.
Proof. Admitted.

Lemma proof_of_p079_decimal_to_binary_return_wit_1 : p079_decimal_to_binary_return_wit_1.
Proof. Admitted.

Lemma proof_of_p079_decimal_to_binary_return_wit_2 : p079_decimal_to_binary_return_wit_2.
Proof. Admitted.
