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
From SimpleC.EE.CAV.verify_20260712_1439345084_p153_Strongest_Extension Require Import p153_Strongest_Extension_goal.
From SimpleC.EE.CAV.verify_20260712_1439345084_p153_Strongest_Extension Require Import p153_Strongest_Extension_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p153_Strongest_Extension.
Local Open Scope sac.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_1 : extension_strength_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_6_split_goal_2 : extension_strength_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_6 : extension_strength_safety_wit_6.
Proof.
  left.
  intros.
  unfold strength_scan_state_153 in PreH12.
  entailer!.
Qed.

Lemma proof_of_extension_strength_safety_wit_14_split_goal_1 : extension_strength_safety_wit_14_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_14_split_goal_2 : extension_strength_safety_wit_14_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_safety_wit_14 : extension_strength_safety_wit_14.
Proof.
  left.
  intros.
  unfold strength_scan_state_153 in PreH14.
  entailer!.
Qed.

Lemma proof_of_extension_strength_entail_wit_1_split_goal_1 : extension_strength_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_1_split_goal_2 : extension_strength_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_1 : extension_strength_entail_wit_1.
Proof.
  right.
  intros.
  entailer!.
  - rewrite PreH1.
    apply string_length_nonneg.
  - unfold strength_scan_state_153.
    split.
    + split.
      * lia.
      * apply string_length_nonneg.
    + split.
      * reflexivity.
      * lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_1 : extension_strength_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_2 : extension_strength_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2_split_goal_3 : extension_strength_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_2 : extension_strength_entail_wit_2.
Proof.
  right.
  intros.
  entailer!.
  - assert (0 <= j <= string_length str) as Hj by (rewrite <- PreH6; lia).
    pose proof (c_string_char_bound str j PreH3 Hj) as Hb.
    lia.
  - assert (0 <= j <= string_length str) as Hj by (rewrite <- PreH6; lia).
    pose proof (c_string_char_bound str j PreH3 Hj) as Hb.
    lia.
  - assert (0 <= j < string_length str) as Hj by (rewrite <- PreH6; lia).
    rewrite c_string_Znth_inside by exact Hj.
    reflexivity.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_1_split_goal_1 : extension_strength_entail_wit_3_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_1 : extension_strength_entail_wit_3_1.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH15 |- *.
  destruct PreH15 as [Hrange [Hstrength Hbound]].
  assert (0 <= j < string_length str) as Hj by (rewrite <- PreH9; lia).
  split.
  - lia.
  - split.
    + rewrite string_lib.helper_sublist_snoc_Z with (d := 0) by exact Hj.
      assert (Hsnoc :
        forall prefix x,
          extension_strength_z (prefix ++ x :: nil) =
          extension_strength_z prefix + char_strength_delta_153 x).
      {
        intros prefix x.
        induction prefix as [|a rest IH]; simpl;
          [ring_simplify; reflexivity | rewrite IH; ring_simplify; reflexivity].
      }
      rewrite Hsnoc.
      rewrite Hstrength.
      subst chr.
      replace (char_strength_delta_153 (Znth j str 0)) with (-1).
      * lia.
      * unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        assert (Z.leb 65 (Znth j str 0) = true) as H65 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 90 = false) as H90 by (apply Z.leb_gt; lia).
        assert (Z.leb 97 (Znth j str 0) = true) as H97 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 122 = true) as H122 by (apply Z.leb_le; lia).
        rewrite H65, H90, H97, H122.
        cbn. lia.
    + lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_2_split_goal_1 : extension_strength_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_2 : extension_strength_entail_wit_3_2.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH15 |- *.
  destruct PreH15 as [Hrange [Hstrength Hbound]].
  assert (0 <= j < string_length str) as Hj by (rewrite <- PreH9; lia).
  split.
  - lia.
  - split.
    + rewrite string_lib.helper_sublist_snoc_Z with (d := 0) by exact Hj.
      assert (Hsnoc :
        forall prefix x,
          extension_strength_z (prefix ++ x :: nil) =
          extension_strength_z prefix + char_strength_delta_153 x).
      {
        intros prefix x.
        induction prefix as [|a rest IH]; simpl;
          [ring_simplify; reflexivity | rewrite IH; ring_simplify; reflexivity].
      }
      rewrite Hsnoc.
      rewrite Hstrength.
      subst chr.
      replace (char_strength_delta_153 (Znth j str 0)) with 0.
      * lia.
      * unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        assert (Z.leb 65 (Znth j str 0) = true) as H65 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 90 = false) as H90 by (apply Z.leb_gt; lia).
        assert (Z.leb 97 (Znth j str 0) = true) as H97 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 122 = false) as H122 by (apply Z.leb_gt; lia).
        rewrite H65, H90, H97, H122.
        cbn. lia.
    + lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_3_split_goal_1 : extension_strength_entail_wit_3_3_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_3 : extension_strength_entail_wit_3_3.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH14 |- *.
  destruct PreH14 as [Hrange [Hstrength Hbound]].
  assert (0 <= j < string_length str) as Hj by (rewrite <- PreH8; lia).
  split.
  - lia.
  - split.
    + rewrite string_lib.helper_sublist_snoc_Z with (d := 0) by exact Hj.
      assert (Hsnoc :
        forall prefix x,
          extension_strength_z (prefix ++ x :: nil) =
          extension_strength_z prefix + char_strength_delta_153 x).
      {
        intros prefix x.
        induction prefix as [|a rest IH]; simpl;
          [ring_simplify; reflexivity | rewrite IH; ring_simplify; reflexivity].
      }
      rewrite Hsnoc.
      rewrite Hstrength.
      subst chr.
      replace (char_strength_delta_153 (Znth j str 0)) with 1.
      * lia.
      * unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        assert (Z.leb 65 (Znth j str 0) = true) as H65 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 90 = true) as H90 by (apply Z.leb_le; lia).
        assert (Z.leb 97 (Znth j str 0) = false) as H97 by (apply Z.leb_gt; lia).
        rewrite H65, H90, H97.
        assert (Z.leb (Znth j str 0) 122 = true) as H122 by (apply Z.leb_le; lia).
        rewrite H122.
        cbn. lia.
    + lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_4_split_goal_1 : extension_strength_entail_wit_3_4_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_4 : extension_strength_entail_wit_3_4.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH14 |- *.
  destruct PreH14 as [Hrange [Hstrength Hbound]].
  assert (0 <= j < string_length str) as Hj by (rewrite <- PreH8; lia).
  split.
  - lia.
  - split.
    + rewrite string_lib.helper_sublist_snoc_Z with (d := 0) by exact Hj.
      assert (Hsnoc :
        forall prefix x,
          extension_strength_z (prefix ++ x :: nil) =
          extension_strength_z prefix + char_strength_delta_153 x).
      {
        intros prefix x.
        induction prefix as [|a rest IH]; simpl;
          [ring_simplify; reflexivity | rewrite IH; ring_simplify; reflexivity].
      }
      rewrite Hsnoc.
      rewrite Hstrength.
      subst chr.
      replace (char_strength_delta_153 (Znth j str 0)) with 0.
      * lia.
      * unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        assert (Z.leb 65 (Znth j str 0) = true) as H65 by (apply Z.leb_le; lia).
        assert (Z.leb (Znth j str 0) 90 = false) as H90 by (apply Z.leb_gt; lia).
        assert (Z.leb 97 (Znth j str 0) = false) as H97 by (apply Z.leb_gt; lia).
        assert (Z.leb (Znth j str 0) 122 = true) as H122 by (apply Z.leb_le; lia).
        rewrite H65, H90, H97, H122.
        cbn. lia.
    + lia.
Qed.

Lemma proof_of_extension_strength_entail_wit_3_5_split_goal_1 : extension_strength_entail_wit_3_5_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_entail_wit_3_5 : extension_strength_entail_wit_3_5.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH13 |- *.
  destruct PreH13 as [Hrange [Hstrength Hbound]].
  assert (0 <= j < string_length str) as Hj by (rewrite <- PreH7; lia).
  split.
  - lia.
  - split.
    + rewrite string_lib.helper_sublist_snoc_Z with (d := 0) by exact Hj.
      assert (Hsnoc :
        forall prefix x,
          extension_strength_z (prefix ++ x :: nil) =
          extension_strength_z prefix + char_strength_delta_153 x).
      {
        intros prefix x.
        induction prefix as [|a rest IH]; simpl;
          [ring_simplify; reflexivity | rewrite IH; ring_simplify; reflexivity].
      }
      rewrite Hsnoc.
      rewrite Hstrength.
      subst chr.
      replace (char_strength_delta_153 (Znth j str 0)) with 0.
      * lia.
      * unfold char_strength_delta_153, is_upper_z_153, is_lower_z_153.
        assert (Z.leb 65 (Znth j str 0) = false) as H65 by (apply Z.leb_gt; lia).
        assert (Z.leb 97 (Znth j str 0) = false) as H97 by (apply Z.leb_gt; lia).
        rewrite H65, H97.
        cbn. lia.
    + lia.
Qed.

Lemma proof_of_extension_strength_return_wit_1_split_goal_1 : extension_strength_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_extension_strength_return_wit_1 : extension_strength_return_wit_1.
Proof.
  right.
  intros.
  entailer!.
  unfold strength_scan_state_153 in PreH11.
  destruct PreH11 as [Hrange [Hstrength _]].
  rewrite PreH6 in *.
  assert (j = string_length str) by lia.
  subst j.
  rewrite sublist_self in Hstrength by (unfold string_length; lia).
  exact Hstrength.
Qed.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_1 : Strongest_Extension_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_2 : Strongest_Extension_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_3 : Strongest_Extension_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_4 : Strongest_Extension_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1_split_goal_spatial : Strongest_Extension_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_1 : Strongest_Extension_entail_wit_1.
Proof.
  left.
  pre_process_default.
  unfold rows_well_formed_153 in PreH5.
  destruct PreH5 as [Hrows_len Hrow].
  pose proof (Hrow 0 ltac:(lia)) as Hrow0.
  destruct Hrow0 as [Hcstr [Hascii [Hnonul [Hlen100 Hintmax]]]].
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    extensions_pre 0 extensions_size_pre rows).
  - dump_pre_spatial. lia.
  - Intros strongest_ptr.
    Exists strongest_ptr.
    Exists (row_payload_z_153 (Znth 0 rows nil)).
    Exists (Znth 0 rows nil).
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full strongest_ptr
      (Zlength (Znth 0 rows nil)) (Znth 0 rows nil)) with
      (CharArray.full strongest_ptr (Zlength (Znth 0 rows nil))
        (Znth 0 rows nil)).
    entailer!.
    + rewrite Hcstr.
      set (payload := row_payload_z_153 (Znth 0 rows nil)).
      assert (Hpayload : row_payload_z_153 (c_string payload) = payload).
      {
        unfold row_payload_z_153, c_string.
        rewrite Zlength_app.
        change (Zlength (0 :: nil)) with 1.
        replace (Zlength payload + 1 - 1) with (Zlength payload) by lia.
        rewrite Zlength_correct.
        rewrite Nat2Z.id.
        rewrite firstn_app.
        rewrite firstn_all.
        replace (length payload - length payload)%nat with 0%nat by lia.
        rewrite firstn_O.
        rewrite app_nil_r.
        reflexivity.
      }
      rewrite Hpayload.
      unfold store_string, string_length, c_string.
      rewrite Zlength_app.
      simpl.
      entailer!.
    + unfold valid_string.
      split; assumption.
    + split; assumption.
Qed.

Lemma proof_of_Strongest_Extension_entail_wit_2_split_goal_1 : Strongest_Extension_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_2_split_goal_spatial : Strongest_Extension_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_2 : Strongest_Extension_entail_wit_2.
Proof. Admitted.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_1 : Strongest_Extension_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_2 : Strongest_Extension_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_3 : Strongest_Extension_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_4 : Strongest_Extension_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3_split_goal_spatial : Strongest_Extension_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_3 : Strongest_Extension_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_4_split_goal_spatial : Strongest_Extension_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_4 : Strongest_Extension_entail_wit_4.
Proof.
  left.
  pre_process_default.
  Exists cur_l_2.
  Exists cur_row_2.
  Exists cur_ptr.
  Exists strongest_l_2.
  Exists strongest_row_2.
  entailer!.
Qed.

Lemma proof_of_Strongest_Extension_entail_wit_5_1_split_goal_1 : Strongest_Extension_entail_wit_5_1_split_goal_1.
Proof.
  unfold Strongest_Extension_entail_wit_5_1_split_goal_1.
  intros.
  destruct PreH13 as [Hrows_len _].
  destruct PreH29 as [Hk [Hbest [Hmax [Hall Hfirst]]]].
  rewrite PreH21 in PreH26.
  rewrite PreH20 in PreH26.
  unfold best_prefix_state_153.
  repeat split.
  - rewrite Hrows_len.
    lia.
  - lia.
  - exact PreH26.
  - intros j Hj.
    assert (j < i \/ j = i) as [Hlt | ->] by lia.
    + specialize (Hall j).
      lia.
    + rewrite <- PreH26.
      lia.
  - intros j Hj Heq.
    assert (j < i \/ j = i) as [Hlt | ->] by lia.
    + specialize (Hall j).
      exfalso.
      lia.
    + lia.
Qed.

Lemma proof_of_Strongest_Extension_entail_wit_5_1_split_goal_spatial : Strongest_Extension_entail_wit_5_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5_1 : Strongest_Extension_entail_wit_5_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_5_2_split_goal_1 : Strongest_Extension_entail_wit_5_2_split_goal_1.
Proof.
  unfold Strongest_Extension_entail_wit_5_2_split_goal_1.
  intros.
  destruct PreH13 as [Hrows_len _].
  destruct PreH29 as [Hk [Hbest [Hmax [Hall Hfirst]]]].
  rewrite PreH21 in PreH26.
  rewrite PreH20 in PreH26.
  unfold best_prefix_state_153.
  repeat split.
  - rewrite Hrows_len.
    lia.
  - lia.
  - exact Hmax.
  - intros j Hj.
    assert (j < i \/ j = i) as [Hlt | ->] by lia.
    + specialize (Hall j).
      lia.
    + rewrite <- PreH26.
      lia.
  - intros j Hj Heq.
    assert (j < i \/ j = i) as [Hlt | ->] by lia.
    + specialize (Hfirst j).
      lia.
    + lia.
Qed.

Lemma proof_of_Strongest_Extension_entail_wit_5_2_split_goal_spatial : Strongest_Extension_entail_wit_5_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_5_2 : Strongest_Extension_entail_wit_5_2.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_1 : Strongest_Extension_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_2 : Strongest_Extension_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_3 : Strongest_Extension_entail_wit_6_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_4 : Strongest_Extension_entail_wit_6_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_5 : Strongest_Extension_entail_wit_6_split_goal_5.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_6 : Strongest_Extension_entail_wit_6_split_goal_6.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6_split_goal_spatial : Strongest_Extension_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_6 : Strongest_Extension_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_7_split_goal_spatial : Strongest_Extension_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_7 : Strongest_Extension_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_entail_wit_9_split_goal_1 : Strongest_Extension_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_9_split_goal_2 : Strongest_Extension_entail_wit_9_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_9_split_goal_spatial : Strongest_Extension_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_Strongest_Extension_entail_wit_9 : Strongest_Extension_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_return_wit_1 : Strongest_Extension_return_wit_1.
Proof. Admitted. 

Lemma proof_of_Strongest_Extension_partial_solve_wit_6_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_6_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_6_pure : Strongest_Extension_partial_solve_wit_6_pure.
Proof.
  left.
  intros.
  assert (Hpayload : row_payload_z_153 (c_string strongest_l) = strongest_l).
  {
    unfold row_payload_z_153, c_string, string_length.
    rewrite Zlength_app.
    change (Zlength (0 :: nil)) with 1.
    replace (Zlength strongest_l + 1 - 1) with (Zlength strongest_l) by lia.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_app.
    rewrite firstn_all.
    replace (length strongest_l - length strongest_l)%nat with 0%nat by lia.
    rewrite firstn_O.
    rewrite app_nil_r.
    reflexivity.
  }
  subst retval retval_2 strongest_row.
  entailer!.
  pose proof (string_length_nonneg class_l) as Hclass_nonneg.
  pose proof (string_length_nonneg strongest_l) as Hstrongest_nonneg.
  nia.
Qed.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_7_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_7_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_7_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_7_pure : Strongest_Extension_partial_solve_wit_7_pure.
Proof.
  left.
  intros.
  unfold valid_string in PreH6.
  destruct PreH6 as [Hascii _].
  subst n1.
  entailer!; apply string_length_nonneg.
Qed.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_1 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_2 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_3 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure_split_goal_4 : Strongest_Extension_partial_solve_wit_9_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_Strongest_Extension_partial_solve_wit_9_pure : Strongest_Extension_partial_solve_wit_9_pure.
Proof.
  left.
  intros.
  unfold valid_string in PreH14.
  destruct PreH14 as [Hascii _].
  subst n2.
  assert (Hpayload : row_payload_z_153 (c_string strongest_l) = strongest_l).
  {
    unfold row_payload_z_153, c_string, string_length.
    rewrite Zlength_app.
    change (Zlength (0 :: nil)) with 1.
    replace (Zlength strongest_l + 1 - 1) with (Zlength strongest_l) by lia.
    rewrite Zlength_correct.
    rewrite Nat2Z.id.
    rewrite firstn_app.
    rewrite firstn_all.
    replace (length strongest_l - length strongest_l)%nat with 0%nat by lia.
    rewrite firstn_O.
    rewrite app_nil_r.
    reflexivity.
  }
  entailer!.
  - rewrite Hpayload.
    exact Hascii.
  - rewrite Hpayload.
    unfold string_length.
    reflexivity.
  - apply string_length_nonneg.
  - apply string_length_nonneg.
Qed.
