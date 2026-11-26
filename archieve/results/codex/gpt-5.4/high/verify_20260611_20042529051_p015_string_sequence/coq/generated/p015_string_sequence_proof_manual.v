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
From SimpleC.EE.CAV.verify_20260611_20042529051_p015_string_sequence Require Import p015_string_sequence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p015_string_sequence.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Require Import FunInd.
Local Open Scope sac.

Lemma proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Proof.
  pre_process.
  assert (Hgeneral : forall n base,
    0 < n -> 1 < base ->
    Zlength (base_digits n base) = Zlength (base_digits_pos (n / base) base) + 1).
  {
    intros n base Hn Hb.
    functional induction (base_digits n base).
    - lia.
    - lia.
    - rewrite Zlength_cons.
      rewrite Z.div_small by lia.
      unfold base_digits_pos.
      simpl.
      lia.
    - simpl.
      unfold base_digits_pos.
      replace ((n / base <=? 0)%Z) with false by
        (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
      rewrite Zlength_app, Zlength_cons.
      simpl.
      lia.
  }
  assert (Hdigits_le : forall n base,
    0 < n -> 1 < base ->
    Zlength (base_digits n base) <= n).
  {
    intros n base Hn Hb.
    functional induction (base_digits n base).
    - lia.
    - lia.
    - rewrite Zlength_cons.
      simpl.
      lia.
    - rewrite Zlength_app, Zlength_cons.
      simpl.
      assert (0 < n / base) by (apply Z.div_str_pos; lia).
      assert (n / base < n) by (apply Z.div_lt; lia).
      lia.
  }
  assert (Hlen :
    Zlength (base_digits_pos t 10) =
    Zlength (base_digits_pos (t / 10) 10) + 1).
  {
    unfold base_digits_pos.
    replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
    apply Hgeneral; lia.
  }
  unfold base_count_state in H14.
  destruct H14 as [_ [_ Hcount]].
  assert (0 <= Zlength (base_digits_pos (t / 10) 10)) by apply Zlength_nonneg.
  assert (Hstep : digits + 1 <= Zlength (base_digits_pos i 10)).
  {
    rewrite Hlen in Hcount.
    lia.
  }
  assert (Hi_len : Zlength (base_digits_pos i 10) <= i).
  {
    unfold base_digits_pos.
    replace ((i <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
    apply Hdigits_le; lia.
  }
  assert (Hdigits_bound : digits + 1 <= i) by lia.
  assert (Hupper : digits + 1 <= INT_MAX) by lia.
  assert (Hlower : INT_MIN <= digits + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_safety_wit_34 : p015_string_sequence_safety_wit_34.
Proof.
  pre_process.
  assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
  assert (Hupper : 48 + t % 10 <= INT_MAX) by lia.
  assert (Hlower : INT_MIN <= 48 + t % 10) by lia.
  entailer!.
  all: try exact Hlower; try exact Hupper.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Proof.
  pre_process.
  assert (Hseq1 : sequence_prefix 1 = 48 :: nil).
  {
    unfold sequence_prefix, sequence_prefix_nat, zlist_of_string.
    reflexivity.
  }
  rewrite Hseq1.
  unfold CharArray.full, store_array.
  simpl store_array_rec.
  entailer!.
  - intros p [Hp0 Hp1].
    assert (p = 0) by lia.
    subst p.
    simpl.
    discriminate.
  - lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full out k (sequence_prefix i)).
    cancel (CharArray.undef_seg out k cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold base_count_state, base_digits_pos.
    replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
    lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_3 : p015_string_sequence_entail_wit_3.
Proof.
  pre_process.
  assert (Hgeneral : forall n base,
    0 < n -> 1 < base ->
    Zlength (base_digits n base) = Zlength (base_digits_pos (n / base) base) + 1).
  {
    intros n base Hn Hb.
    functional induction (base_digits n base).
    - lia.
    - lia.
    - rewrite Zlength_cons.
      rewrite Z.div_small by lia.
      unfold base_digits_pos.
      simpl.
      lia.
    - simpl.
      unfold base_digits_pos.
      replace ((n / base <=? 0)%Z) with false by
        (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
      rewrite Zlength_app, Zlength_cons.
      simpl.
      lia.
  }
  assert (Hlen :
    Zlength (base_digits_pos t 10) =
    Zlength (base_digits_pos (t / 10) 10) + 1).
  {
    unfold base_digits_pos.
    replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
    apply Hgeneral; lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full out k (sequence_prefix i)).
    cancel (CharArray.undef_seg out k cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold base_count_state in *.
    lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Proof.
  pre_process.
  unfold repeat_Z.
  simpl.
  split_pure_spatial.
  - cancel (CharArray.full out (k + 1) (app (sequence_prefix i) (32 :: nil))).
    cancel (CharArray.undef_seg out (k + 1) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    intros p [Hp0 Hp1].
    destruct (Z_lt_ge_dec p k).
    + firstorder lia.
    + assert (p = k) by lia.
      subst p.
      simpl.
      discriminate.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Proof.
  pre_process.
  rewrite repeat_Z_tail by lia.
  split_pure_spatial.
  - cancel (CharArray.full out (k + (j + 1)) (app (sequence_prefix i) (32 :: (repeat_Z 0 j ++ 0 :: nil)))).
    cancel (CharArray.undef_seg out (k + (j + 1)) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Proof.
  pre_process.
  assert (Hnonempty : forall n base,
    0 < n -> 1 < base -> 0 < Zlength (base_digits n base)).
  {
    refine (base_digits_ind
      (fun n base res =>
        0 < n -> 1 < base -> 0 < Zlength res)
      _ _ _ _).
    - intros. lia.
    - intros. lia.
    - intros. simpl. lia.
    - intros. rewrite Zlength_app, Zlength_cons. lia.
  }
  assert (Hj : j = digits) by lia.
  subst j.
  Exists (repeat_Z 0 digits).
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits) (app (sequence_prefix i) (32 :: repeat_Z 0 digits))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold base_fill_full_state, base_fill_state.
      exists nil.
      split.
      * split; [lia|].
        split.
        { unfold base_count_state in H15.
          unfold base_digits_pos in H15.
          replace ((i <=? 0)%Z) with false in H15 by
            (symmetry; apply Z.leb_gt; lia).
          replace ((0 <=? 0)%Z) with true in H15 by reflexivity.
          lia. }
        { unfold base_digits_pos.
          replace ((i <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
          rewrite app_nil_r.
          reflexivity. }
      * reflexivity.
    + unfold base_count_state in H15.
      unfold base_digits_pos in H15.
      replace ((i <=? 0)%Z) with false in H15 by
        (symmetry; apply Z.leb_gt; lia).
      assert (0 < Zlength (base_digits i 10)) by (apply Hnonempty; lia).
      lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Proof.
  pre_process.
  Exists digits_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits) (app (sequence_prefix i) (32 :: digits_l_2))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Proof.
  pre_process.
  rewrite signed_last_nbits_eq by lia.
  Exists (replace_Znth fill (48 + (t mod 10)) digits_l_2).
  split_pure_spatial.
  - rewrite replace_Znth_app_r by lia.
    replace (k + fill - Zlength (sequence_prefix i)) with (fill + 1) by lia.
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_cons by lia.
    cancel (CharArray.full out (k + digits)
      (app (sequence_prefix i) (32 :: replace_Znth fill (48 + (t mod 10)) digits_l_2))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold base_fill_full_state, base_fill_state in *.
    destruct H18 as [suffix [Hstate Hdigits]].
    exists (48 + (t mod 10) :: suffix).
    split.
    + destruct Hstate as [Ht0 [Hfill [Hlen Hbase]]].
      split; [apply Z.div_pos; lia|].
      split; [lia|].
      split.
      * assert (Hlen_step :
          Zlength (base_digits_pos t 10) =
          Zlength (base_digits_pos (t / 10) 10) + 1).
        {
          unfold base_digits_pos.
          functional induction (base_digits t 10).
          - lia.
          - lia.
          - rewrite Zlength_cons.
            rewrite Z.div_small by lia.
            unfold base_digits_pos.
            simpl.
            lia.
          - simpl.
            unfold base_digits_pos.
            rewrite Z.leb_gt by (apply Z.div_str_pos; lia).
            rewrite Zlength_app, Zlength_cons.
            lia.
        }
        lia.
      * unfold base_digits_pos in *.
        destruct (Z.leb_spec t 0); [lia|].
        functional induction (base_digits t 10).
        { lia. }
        { lia. }
        { simpl in *.
          unfold base_digits_pos in Hbase.
          rewrite Z.div_small by lia in Hbase.
          simpl in Hbase.
          inversion Hbase.
          reflexivity. }
        { simpl in *.
          unfold base_digits_pos in Hbase.
          rewrite Z.leb_gt by (apply Z.div_str_pos; lia) in Hbase.
          inversion Hbase.
          subst suffix.
          reflexivity. }
    + subst digits_l_2.
      rewrite repeat_Z_tail by lia.
      rewrite replace_Znth_app_r by (rewrite Zlength_app, Zlength_cons; unfold repeat_Z; rewrite Zlength_correct, repeat_length; lia).
      rewrite replace_Znth_cons by lia.
      reflexivity.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_9 : p015_string_sequence_entail_wit_9.
Proof.
  pre_process.
  assert (Hi : i = n_pre + 1 \/ i <= n_pre) by lia.
  split_pure_spatial.
  - cancel (CharArray.full out (k + digits) (app (sequence_prefix i) (32 :: digits_l))).
    cancel (CharArray.undef_seg out (k + digits) cap).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold base_fill_full_state, base_fill_state in H18.
      destruct H18 as [suffix [Hstate Hdigits]].
      destruct Hstate as [Ht0 [Hfill [Hlen Hbase]]].
      unfold base_digits_pos in Hlen.
      rewrite Z.leb_le in Hlen.
      lia.
    + unfold base_fill_full_state, base_fill_state in H18.
      destruct H18 as [suffix [Hstate Hdigits]].
      destruct Hstate as [Ht0 [Hfill [Hlen Hbase]]].
      unfold base_digits_pos in Hbase.
      rewrite Z.leb_gt by lia in Hbase.
      subst suffix.
      exact Hbase.
    + intros p [Hp0 Hp1].
      assert (Hpseq : Znth p (app (sequence_prefix i) (32 :: digits_l)) 0 <> 0).
      {
        rewrite <- H20.
        simpl.
        firstorder lia.
      }
      exact Hpseq.
Qed.

Lemma proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n_pre + 1) by lia.
  subst i.
  Exists cap_2, (sequence_prefix (n_pre + 1)), k_2.
  split_pure_spatial.
  - cancel (CharArray.full out (k_2 + 1) (app (sequence_prefix (n_pre + 1)) (0 :: nil))).
    cancel (CharArray.undef_seg out (k_2 + 1) cap_2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + intros k [Hk0 Hk1].
      firstorder lia.
    + unfold problem_15_spec.
      reflexivity.
Qed.
