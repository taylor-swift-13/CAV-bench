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
From SimpleC.EE.CAV.verify_20260718_05092817755_p111_histogram Require Import p111_histogram_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold problem_111_scan_state_z in PreH16.
    destruct PreH16 as [_ [_ Hbounds]].
    assert (Hcur : 0 <= Znth i (c_string input) 0 < 256) by lia.
    specialize (Hbounds _ Hcur).
    lia.
  - dump_pre_spatial.
    unfold problem_111_scan_state_z in PreH16.
    destruct PreH16 as [_ [_ Hbounds]].
    assert (Hcur : 0 <= Znth i (c_string input) 0 < 256) by lia.
    specialize (Hbounds _ Hcur).
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    change (sublist 0 0 (counts_at_111 input 0)) with (@nil Z).
    reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof.
  right.
  intros.
  assert (Hcounts0 : counts_at_111 input 0 = repeat 0 256) by (vm_compute; reflexivity).
  assert (Hlen : Zlength (repeat 0 256) = 256) by (vm_compute; reflexivity).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    rewrite Hcounts0.
    rewrite (sublist_split 0 (i + 1) i (repeat 0 256)).
    2: lia.
    2: rewrite Hlen; lia.
    rewrite (sublist_single 0 i (repeat 0 256)).
    2: rewrite Hlen; lia.
    rewrite Znth_repeat.
    reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof.
  right.
  intros.
  assert (Hi : i = 256) by lia.
  assert (Hcounts0 : counts_at_111 input 0 = repeat 0 256) by (vm_compute; reflexivity).
  assert (Hlen : Zlength (repeat 0 256) = 256) by (vm_compute; reflexivity).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      subst i.
      unfold problem_111_scan_state_z.
      rewrite Hcounts0.
      rewrite (sublist_self (repeat 0 256) 256) by exact Hlen.
      split.
      * reflexivity.
      * split.
        -- subst max. vm_compute. reflexivity.
        -- intros z Hz.
           rewrite Znth_repeat.
           lia.
    + dump_pre_spatial.
      apply string_length_nonneg.
Qed.

Lemma proof_of_histogram_entail_wit_4_3 : histogram_entail_wit_4_3.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH10.
        lia. }
      lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH10.
        lia. }
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_4_4 : histogram_entail_wit_4_4.
Proof.
  right.
  intros.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH11.
        lia. }
      lia.
    + dump_pre_spatial.
      assert (Hi_lt : i < string_length input) by
        (apply c_string_nonzero_lt_length; try assumption; lia).
      assert (Hrange : 0 <= Znth i (c_string input) 0 < 256).
      { rewrite (c_string_Znth_inside input i 0) by lia.
        apply PreH11.
        lia. }
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_5 : histogram_entail_wit_5.
Proof.
  right.
  intros.
  Exists (@nil Z).
  Exists (@nil Z).
  rewrite PreH5.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg values 256).
  rewrite (CharArray.seg_empty keys 0 0).
  Intros.
  rewrite (IntArray.seg_empty values 0 0).
  Intros.
  unfold p111_histogram.problem_111_output_prefix_z,
         p111_histogram.selected_keys_111,
         p111_histogram.selected_values_111 in *.
  simpl in *.
  assert (Hi_eq : i = string_lib.string_length input) by
    (apply string_lib.c_string_zero_index_eq_length; try assumption; lia).
  subst i.
  split_pures.
  cancel.
  entailer!.
Qed.

Lemma proof_of_histogram_entail_wit_6_1 : histogram_entail_wit_6_1.
Proof.
  right.
  intros.
  assert (Hkeys_hit :
      selected_keys_111 counts_2 max (i + 1) =
      app (selected_keys_111 counts_2 max i) (cons i nil)).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    rewrite PreH2.
    rewrite Z.eqb_refl.
    assert (Z.ltb 0 max = true) by (apply Z.ltb_lt; lia).
    rewrite H.
    reflexivity. }
  assert (Hvalues_hit :
      selected_values_111 counts_2 max (i + 1) =
      app (selected_values_111 counts_2 max i) (cons (Znth i counts_2 0) nil)).
  { unfold selected_values_111.
    rewrite Hkeys_hit.
    rewrite map_app.
    simpl.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_111_output_prefix_z in PreH19 |- *.
      destruct PreH19 as [Hkeys Hvalues].
      split.
      * rewrite Hkeys.
        symmetry.
        exact Hkeys_hit.
      * rewrite Hvalues.
        symmetry.
        exact Hvalues_hit.
    + dump_pre_spatial.
      rewrite PreH10.
      rewrite !Zlength_correct.
      rewrite app_length.
      simpl.
      lia.
    + dump_pre_spatial.
      rewrite PreH9.
      rewrite !Zlength_correct.
      rewrite app_length.
      simpl.
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_6_2 : histogram_entail_wit_6_2.
Proof.
  right.
  intros.
  assert (Hkeys_miss :
      selected_keys_111 counts_2 max (i + 1) =
      selected_keys_111 counts_2 max i).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Heqb : Z.eqb (Znth i counts_2 0) max = false) by
      (apply Z.eqb_neq; exact PreH1).
    rewrite Heqb.
    simpl.
    rewrite app_nil_r.
    reflexivity. }
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_111_output_prefix_z in PreH18 |- *.
    destruct PreH18 as [Hkeys Hvalues].
    split.
    + rewrite Hkeys.
      symmetry.
      exact Hkeys_miss.
    + rewrite Hvalues.
      unfold selected_values_111.
      rewrite Hkeys_miss.
      reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_6_3 : histogram_entail_wit_6_3.
Proof.
  right.
  intros.
  assert (Hkeys_miss :
      selected_keys_111 counts_2 max (i + 1) =
      selected_keys_111 counts_2 max i).
  { unfold selected_keys_111.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite seq_S.
    rewrite map_app.
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    assert (Z.ltb 0 max = false) by (apply Z.ltb_ge; lia).
    rewrite H.
    destruct (Z.eqb (Znth i counts_2 0) max); simpl; rewrite app_nil_r; reflexivity. }
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_111_output_prefix_z in PreH19 |- *.
    destruct PreH19 as [Hkeys Hvalues].
    split.
    + rewrite Hkeys.
      symmetry.
      exact Hkeys_miss.
    + rewrite Hvalues.
      unfold selected_values_111.
      rewrite Hkeys_miss.
      reflexivity.
Qed.
