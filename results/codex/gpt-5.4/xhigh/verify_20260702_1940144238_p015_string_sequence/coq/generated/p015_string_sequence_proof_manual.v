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
From SimpleC.EE.CAV.verify_20260702_1940144238_p015_string_sequence Require Import p015_string_sequence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p015_string_sequence.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Local Open Scope sac.

Lemma proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Proof. Admitted.

Lemma proof_of_p015_string_sequence_safety_wit_34 : p015_string_sequence_safety_wit_34.
Proof. Admitted.

Lemma proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Proof. Admitted.

Lemma proof_of_p015_string_sequence_entail_wit_3 : p015_string_sequence_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Proof.
  pre_process.
  unfold repeat_Z.
  simpl.
  split_pure_spatial.
  - replace (k + 1 + 0) with (k + 1) by lia.
    rewrite app_nil_r.
    cancel (CharArray.full out (k + 1) (app (sequence_prefix i) (32 :: nil))).
    cancel (CharArray.undef_seg out (k + 1) cap).
  - split_pures.
    all: solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Proof.
  pre_process.
  rewrite repeat_Z_tail by lia.
  split_pure_spatial.
  - replace (k + j + 1) with (k + (j + 1)) by lia.
    repeat rewrite app_assoc.
    cancel (CharArray.full out (k + (j + 1))
      (app (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 j)) (0 :: nil))).
    cancel (CharArray.undef_seg out (k + (j + 1)) cap).
  - split_pures.
    all: solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Proof.
  pre_process.
  assert (j = digits) by lia.
  subst j.
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits)
      (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 digits))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures.
    all: solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Proof.
  pre_process.
  Exists (repeat_Z 0 digits).
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits)
      (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 digits))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures.
    all: try solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
    + dump_pre_spatial.
      intros _.
      rewrite H13.
      assert (0 < Zlength (base_digits i 10)).
      {
        rewrite base_digits_equation.
        change ((10 <=? 1)%Z) with false.
        replace ((i <=? 0)%Z) with false by
          (symmetry; apply Z.leb_gt; lia).
        destruct ((i <? 10)%Z) eqn: Hi10.
        - rewrite Zlength_cons, Zlength_nil. lia.
        - rewrite Zlength_app.
          rewrite Zlength_cons, Zlength_nil.
          assert (0 <= Zlength (base_digits (i / 10) 10)) by apply Zlength_nonneg.
          lia.
      }
      lia.
    + try dump_pre_spatial.
      unfold repeat_Z.
      rewrite Zlength_correct, repeat_length, Z2Nat.id by lia.
      lia.
    + try dump_pre_spatial.
      unfold base_fill_full_state, base_fill_state.
      exists nil.
      split.
      * repeat split.
        -- lia.
        -- exact H12.
        -- unfold base_digits_pos.
           replace ((i <=? 0)%Z) with false by
             (symmetry; apply Z.leb_gt; lia).
           exact H13.
        -- unfold base_digits_pos.
           replace ((i <=? 0)%Z) with false by
             (symmetry; apply Z.leb_gt; lia).
           rewrite app_nil_r.
           reflexivity.
      * rewrite app_nil_r.
        reflexivity.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_9 : p015_string_sequence_entail_wit_9.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits)
      (app (app (sequence_prefix i) (32 :: nil)) out_l_2)).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures.
    all: try solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
    + dump_pre_spatial.
      assert (0 < fill) by (apply H14; exact H).
      pose proof (Zlength_nonneg (sequence_prefix i)).
      lia.
    + try dump_pre_spatial.
      replace (fill - 1 + 1) with fill by lia.
      exact H19.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_10 : p015_string_sequence_entail_wit_10.
Proof.
  pre_process.
  destruct H19 as [suffix [[Ht_nonneg [Hfill_nonneg [Hfill_len Hbase]]] Hout_l_2]].
  assert (Ht_pos : 0 < t).
  {
    destruct (Z.eq_dec t 0) as [Ht0 | Ht0].
    - subst t.
      unfold base_digits_pos in Hfill_len.
      rewrite Z.leb_refl in Hfill_len.
      simpl in Hfill_len.
      rewrite Zlength_nil in Hfill_len.
      lia.
    - lia.
  }
  assert (Hdigit_cast : signed_last_nbits (48 + t mod 10) 8 = 48 + t mod 10).
  {
    rewrite signed_last_nbits_eq; try lia.
    pose proof (Z.mod_pos_bound t 10 ltac:(lia)).
    lia.
  }
  assert (Hdigits_decomp :
    base_digits_pos t 10 =
    base_digits_pos (t / 10) 10 ++ (48 + t mod 10) :: nil).
  {
    unfold base_digits_pos.
    replace ((t <=? 0)%Z) with false by
      (symmetry; apply Z.leb_gt; lia).
    rewrite base_digits_equation.
    change ((10 <=? 1)%Z) with false.
    replace ((t <=? 0)%Z) with false by
      (symmetry; apply Z.leb_gt; lia).
    destruct (Z.ltb_spec t 10).
    - replace (t / 10) with 0 by (symmetry; apply Z.div_small; lia).
      assert (Htmod : t mod 10 = t) by (apply Z.mod_small; lia).
      simpl.
      rewrite Htmod.
      reflexivity.
    - assert (0 < t / 10) by (apply Z.div_str_pos; lia).
      replace (((t / 10) <=? 0)%Z) with false by
        (symmetry; apply Z.leb_gt; lia).
      reflexivity.
  }
  assert (Hfill_q : fill = Zlength (base_digits_pos (t / 10) 10)).
  {
    rewrite Hdigits_decomp in Hfill_len.
    rewrite Zlength_app in Hfill_len.
    rewrite Zlength_cons, Zlength_nil in Hfill_len.
    lia.
  }
  Exists (repeat_Z 0 fill ++ (48 + t mod 10) :: suffix).
  split_pure_spatial.
  - rewrite Hout_l_2.
    assert (Hrepeat_fill_len : Zlength (repeat_Z 0 fill) = fill).
    {
      unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      rewrite Z2Nat.id by lia.
      lia.
    }
    assert (Hprefix_len :
      Zlength (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 fill)) =
      k + fill).
    {
      rewrite Zlength_app, Zlength_app, Zlength_cons, Zlength_nil.
      rewrite H14, Hrepeat_fill_len.
      lia.
    }
    rewrite repeat_Z_tail by lia.
    repeat rewrite <- app_assoc.
    replace (k + fill) with
      (Zlength (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 fill)))
      by (rewrite Hprefix_len; lia).
    rewrite replace_Znth_app_r by (rewrite Hprefix_len; lia).
    rewrite replace_Znth_nothing by (rewrite Hprefix_len; lia).
    simpl.
    cancel (CharArray.full out (k + digits)
      (app (app (app (sequence_prefix i) (32 :: nil)) (repeat_Z 0 fill))
        ((48 + t mod 10) :: suffix))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures.
    all: try solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
    + dump_pre_spatial.
      intros Hq.
      rewrite Hfill_q.
      unfold base_digits_pos.
      replace (((t / 10) <=? 0)%Z) with false by
        (symmetry; apply Z.leb_gt; lia).
      assert (0 < Zlength (base_digits (t / 10) 10)).
      {
        rewrite base_digits_equation.
        change ((10 <=? 1)%Z) with false.
        replace (((t / 10) <=? 0)%Z) with false by
          (symmetry; apply Z.leb_gt; lia).
        destruct (((t / 10) <? 10)%Z) eqn: Hqt.
        - rewrite Zlength_cons, Zlength_nil. lia.
        - rewrite Zlength_app.
          rewrite Zlength_cons, Zlength_nil.
          assert (0 <= Zlength (base_digits ((t / 10) / 10) 10)) by
            apply Zlength_nonneg.
          lia.
      }
      lia.
    + dump_pre_spatial.
      intros Hq0.
      rewrite Hfill_q.
      unfold base_digits_pos.
      rewrite Hq0, Z.leb_refl.
      simpl.
      lia.
    + try dump_pre_spatial.
      rewrite Zlength_app.
      simpl.
      rewrite <- H18.
      rewrite Hout_l_2.
      rewrite repeat_Z_tail by lia.
      rewrite Zlength_app.
      simpl.
      lia.
    + try dump_pre_spatial.
      unfold base_fill_full_state, base_fill_state.
      exists ((48 + t mod 10) :: suffix).
      split.
      * repeat split.
        -- apply Z.div_pos; lia.
        -- exact H12.
        -- exact Hfill_q.
        -- rewrite Hbase.
           rewrite Hdigits_decomp.
           rewrite app_assoc.
           reflexivity.
      * reflexivity.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_11 : p015_string_sequence_entail_wit_11.
Proof.
  pre_process.
  destruct H19 as [suffix [[Ht_nonneg [Hfill_nonneg [Hfill_len Hbase]]] Hout_l]].
  assert (Ht0 : t = 0) by lia.
  assert (Hfill0 : fill = 0) by (apply H15; exact Ht0).
  subst t fill.
  assert (Hout_eq : out_l = base_digits i 10).
  {
    unfold base_digits_pos in Hbase.
    rewrite Z.leb_refl in Hbase.
    simpl in Hbase.
    rewrite app_nil_l in Hbase.
    symmetry in Hbase.
    subst suffix.
    unfold repeat_Z in Hout_l.
    simpl in Hout_l.
    exact Hout_l.
  }
  assert (Hseq :
    sequence_prefix (i + 1) =
    app (app (sequence_prefix i) (32 :: nil)) (base_digits i 10)).
  {
    destruct (Z.to_nat i) as [|m] eqn: Hi_nat.
    - apply Z2Nat.inj_0 in Hi_nat; lia.
    - unfold sequence_prefix.
      rewrite Z2Nat.inj_add by lia.
      rewrite Hi_nat.
      simpl.
      replace (Z.of_nat (S m)) with i by lia.
      reflexivity.
  }
  split_pure_spatial.
  - rewrite Hout_eq.
    rewrite <- Hseq.
    cancel (CharArray.full out (k + digits) (sequence_prefix (i + 1))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures.
    all: try solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_12 : p015_string_sequence_entail_wit_12.
Proof. Admitted. 

Lemma proof_of_p015_string_sequence_entail_wit_13 : p015_string_sequence_entail_wit_13.
Proof.
  pre_process.
  assert (i = n + 1) by lia.
  subst i.
  split_pure_spatial.
  - unfold sequence_output.
    cancel (CharArray.full out k (sequence_prefix (n + 1))).
    cancel (CharArray.undef_seg out k cap).
  - split_pures.
    all: solve [dump_pre_spatial; first [assumption | reflexivity | lia]].
Qed.

Lemma proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Proof. Admitted. 
