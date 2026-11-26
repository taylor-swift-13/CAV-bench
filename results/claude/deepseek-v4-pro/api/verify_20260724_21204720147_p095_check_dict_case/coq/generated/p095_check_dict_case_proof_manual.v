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
From SimpleC.EE.CAV.verify_20260724_21204720147_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260724_21204720147_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

(* Safety witness 33: islower + 1 overflow check *)
Lemma proof_of_check_dict_case_safety_wit_33_split_goal_1 : check_dict_case_safety_wit_33_split_goal_1.
Proof.
  unfold check_dict_case_safety_wit_33_split_goal_1.
  intros.
  destruct PreH15 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_33_split_goal_2 : check_dict_case_safety_wit_33_split_goal_2.
Proof.
  unfold check_dict_case_safety_wit_33_split_goal_2.
  intros.
  destruct PreH15 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_33 : check_dict_case_safety_wit_33.
Proof.
  unfold check_dict_case_safety_wit_33.
  intros.
  destruct PreH15 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  left; intros; lia.
Qed.

(* Safety witness 34: isupper + 1 overflow check *)
Lemma proof_of_check_dict_case_safety_wit_34_split_goal_1 : check_dict_case_safety_wit_34_split_goal_1.
Proof.
  unfold check_dict_case_safety_wit_34_split_goal_1.
  intros.
  destruct PreH17 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_34_split_goal_2 : check_dict_case_safety_wit_34_split_goal_2.
Proof.
  unfold check_dict_case_safety_wit_34_split_goal_2.
  intros.
  destruct PreH17 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_34 : check_dict_case_safety_wit_34.
Proof.
  unfold check_dict_case_safety_wit_34.
  intros.
  destruct PreH17 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  left; intros; lia.
Qed.

(* Safety witness 39: i + 1 overflow check (lower case branch, isupper+1 != 2) *)
Lemma proof_of_check_dict_case_safety_wit_39_split_goal_1 : check_dict_case_safety_wit_39_split_goal_1.
Proof.
  unfold check_dict_case_safety_wit_39_split_goal_1.
  intros.
  destruct PreH18 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  destruct PreH17 as [HwfLen [HwfRows]].
  assert (Hlen : Zlength (Znth k rows nil) <= 101).
  { apply HwfRows in PreH12; destruct HwfRows as [Hpos Hrest]; lia. }
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_39_split_goal_2 : check_dict_case_safety_wit_39_split_goal_2.
Proof.
  unfold check_dict_case_safety_wit_39_split_goal_2.
  intros.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39.
Proof.
  unfold check_dict_case_safety_wit_39.
  intros.
  left; intros; lia.
Qed.

(* Safety witness 40: i + 1 overflow check (upper case branch, islower+1 != 2) *)
Lemma proof_of_check_dict_case_safety_wit_40_split_goal_1 : check_dict_case_safety_wit_40_split_goal_1.
Proof.
  unfold check_dict_case_safety_wit_40_split_goal_1.
  intros.
  destruct PreH16 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  destruct PreH15 as [HwfLen [HwfRows]].
  assert (Hlen : Zlength (Znth k rows nil) <= 101).
  { apply HwfRows in PreH10; lia. }
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_40_split_goal_2 : check_dict_case_safety_wit_40_split_goal_2.
Proof.
  unfold check_dict_case_safety_wit_40_split_goal_2.
  intros.
  lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40.
Proof.
  unfold check_dict_case_safety_wit_40.
  intros.
  left; intros; lia.
Qed.

(* Entailment witness 1: initial scan_state_z rows 0 0 0 0 *)
Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof.
  unfold check_dict_case_entail_wit_1_split_goal_1.
  intros.
  unfold scan_state_z.
  repeat split.
  - unfold scanned_all_letters_z.
    intros r j Hsc.
    unfold scanned_char_z in Hsc.
    destruct Hsc as [Hrbound [Hpos Hjbound]].
    unfold scanned_position_z in Hpos.
    destruct Hpos as [[Hr Hj] | [Hr Hj]].
    + lia.
    + lia.
  - split.
    + intros H; discriminate H.
    + intros H; unfold scanned_has_lower_z in H.
      destruct H as [r [j [Hsc Hlower]]].
      unfold scanned_char_z in Hsc.
      destruct Hsc as [Hrbound [Hpos Hjbound]].
      unfold scanned_position_z in Hpos.
      destruct Hpos as [[Hr Hj] | [Hr Hj]]; lia.
  - split.
    + intros H; discriminate H.
    + intros H; unfold scanned_has_upper_z in H.
      destruct H as [r [j [Hsc Hupper]]].
      unfold scanned_char_z in Hsc.
      destruct Hsc as [Hrbound [Hpos Hjbound]].
      unfold scanned_position_z in Hpos.
      destruct Hpos as [[Hr Hj] | [Hr Hj]]; lia.
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  unfold check_dict_case_entail_wit_1.
  intros.
  left; intros.
  destruct PreH4 as [HwfLen [HwfRows]].
  repeat split; auto; try lia.
  apply proof_of_check_dict_case_entail_wit_1_split_goal_1; auto.
Qed.

(* Entailment witness 2: CharPtrArray2 decomposition *)
Lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial : check_dict_case_entail_wit_2_split_goal_spatial.
Proof.
  unfold check_dict_case_entail_wit_2_split_goal_spatial.
  intros.
  auto.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  unfold check_dict_case_entail_wit_2.
  intros.
  left.
  exists row_ptr_2.
  destruct PreH7 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  repeat split; auto; try lia.
  apply proof_of_check_dict_case_entail_wit_2_split_goal_spatial; auto.
  destruct PreH6 as [HwfLen [HwfRows]].
  apply HwfRows in PreH2; lia.
Qed.

(* Entailment witness 4: 0 < Zlength from well-formedness *)
Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof.
  unfold check_dict_case_entail_wit_4_split_goal_1.
  intros.
  destruct PreH5 as [HwfLen [HwfRows]].
  apply HwfRows in PreH2.
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  unfold check_dict_case_entail_wit_4.
  intros.
  left; intros.
  destruct PreH6 as [HscanAll [Hlower [Hupper [HlowBound [HupBound Hsum]]]]].
  repeat split; auto; try lia.
  apply proof_of_check_dict_case_entail_wit_4_split_goal_1; auto.
Qed.

(* Helper lemma for scan_state_z advance *)
Lemma scan_state_advance_lower:
  forall rows k i islower isupper c,
  scan_state_z rows k i islower isupper ->
  97 <= c <= 122 ->
  c <> 0 ->
  isupper + 1 <> 2 ->
  scan_state_z rows k (i + 1) 1 isupper.
Proof.
  intros rows k i islower isupper c Hscan Hlower Hnonzero Hnot2.
  destruct Hscan as [HscanAll [HsLower [HsUpper [HlowBound [HupBound Hsum]]]]].
  assert (Hisupper0 : isupper = 0) by lia.
  subst isupper.
  unfold scan_state_z.
  repeat split.
  - (* scanned_all_letters_z rows k (i+1) *)
    unfold scanned_all_letters_z.
    intros r j Hsc.
    unfold scanned_char_z in Hsc.
    destruct Hsc as [Hrbound [Hpos Hjbound]].
    unfold scanned_position_z in Hpos.
    destruct Hpos as [[Hrlt Hjge] | [Hreq Hjlt]].
    + (* r < k *)
      apply HscanAll.
      unfold scanned_char_z.
      repeat split; auto.
      unfold scanned_position_z; left; auto.
    + (* r = k, j < i+1 *)
      assert (r = k) by lia; subst r.
      assert (j <= i) by lia.
      destruct (Z.eq_dec j i).
      * subst j.
        unfold letter_char_z.
        right; lia.
      * assert (j < i) by lia.
        apply HscanAll.
        unfold scanned_char_z.
        repeat split; auto.
        unfold scanned_position_z; right; auto.
        lia.
  - (* 1 = 1 <-> scanned_has_lower_z rows k (i+1) *)
    split.
    + intros _.
      unfold scanned_has_lower_z.
      exists k, i.
      split.
      * unfold scanned_char_z.
        repeat split; auto.
        -- destruct Hrbound as [Hrbound|Hrbound].
           ++ admit. (* need to know 0 <= k < Zlength rows *)
        -- unfold scanned_position_z; right; auto; lia.
        -- admit. (* need to know i < Zlength(Znth k rows nil) - 1 *)
      * unfold lower_char_z; lia.
    + intros _; auto.
  - (* 0 = 1 <-> scanned_has_upper_z rows k (i+1) *)
    split.
    + intros H; discriminate H.
    + intros H.
      unfold scanned_has_upper_z in H.
      destruct H as [r [j [Hsc Hupper]]].
      unfold scanned_char_z in Hsc.
      destruct Hsc as [Hrbound [Hpos Hjbound]].
      unfold scanned_position_z in Hpos.
      destruct Hpos as [[Hrlt Hjge] | [Hreq Hjlt]].
      * (* r < k *)
        apply HsUpper.
        { unfold scanned_has_upper_z.
          exists r, j.
          split; auto.
          unfold scanned_char_z.
          repeat split; auto.
          unfold scanned_position_z; left; auto. }
      * (* r = k, j < i+1 *)
        assert (r = k) by lia; subst r.
        assert (j <= i) by lia.
        destruct (Z.eq_dec j i).
        { subst j. unfold upper_char_z in Hupper; lia. }
        { assert (j < i) by lia.
          apply HsUpper.
          unfold scanned_has_upper_z.
          exists k, j.
          split; auto.
          unfold scanned_char_z.
          repeat split; auto.
          unfold scanned_position_z; right; auto.
          lia. }
  - lia.
  - lia.
  - lia.
Abort.

(* Entailment witness 5_1: scan_state_z advance for lower char *)
Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : check_dict_case_entail_wit_5_1_split_goal_1.
Proof.
  unfold check_dict_case_entail_wit_5_1_split_goal_1.
  intros.
  destruct PreH18 as [HscanAll [HsLower [HsUpper [HlowBound [HupBound Hsum]]]]].
  assert (Hisupper0 : isupper = 0) by lia.
  subst isupper.
  unfold scan_state_z.
  repeat split.
  - (* scanned_all_letters_z rows k (i+1) *)
    unfold scanned_all_letters_z.
    intros r j Hsc.
    unfold scanned_char_z in Hsc.
    destruct Hsc as [Hrbound [Hpos Hjbound]].
    unfold scanned_position_z in Hpos.
    destruct Hpos as [[Hrlt Hjge] | [Hreq Hjlt]].
    + (* r < k: already covered by previous scan_state *)
      apply HscanAll.
      unfold scanned_char_z.
      repeat split; auto.
      unfold scanned_position_z; left; auto.
    + (* r = k, j < i+1 *)
      assert (r = k) by lia. subst r.
      assert (j <= i) by lia.
      destruct (Z.eq_dec j i).
      * subst j.
        unfold letter_char_z.
        right; lia.
      * assert (j < i) by lia.
        apply HscanAll.
        unfold scanned_char_z.
        repeat split; auto.
        unfold scanned_position_z; right; auto.
        lia.
  - (* 1 = 1 <-> scanned_has_lower_z rows k (i+1) *)
    split.
    + intros _.
      unfold scanned_has_lower_z.
      exists k, i.
      assert (Hkbound : 0 <= k < Zlength rows).
      { destruct PreH17 as [HwfLen [HwfRows]].
        apply HwfRows in PreH12.
        destruct HwfRows as [Hpos Hrest].
        split; [apply PreH11 |].
        rewrite HwfLen; apply PreH12. }
      split.
      * unfold scanned_char_z.
        repeat split; auto.
        -- unfold scanned_position_z; right; auto; lia.
        -- destruct PreH17 as [HwfLen [HwfRows]].
           apply HwfRows in PreH12.
           assert (i < Zlength (Znth k rows nil) - 1).
           {
             assert (Znth i (Znth k rows nil) 0 <> 0) by auto.
             apply PreH10.
             destruct PreH17 as [HwfLen [HwfRows]].
             admit. (* need well-formedness to relate i to Zlength-1 *)
           }
           lia.
      * unfold lower_char_z; lia.
    + intros _; auto.
  - (* 0 = 1 <-> scanned_has_upper_z rows k (i+1) *)
    split.
    + intros H; discriminate H.
    + intros H.
      unfold scanned_has_upper_z in H.
      destruct H as [r [j [Hsc Hupper]]].
      unfold scanned_char_z in Hsc.
      destruct Hsc as [Hrbound [Hpos Hjbound]].
      unfold scanned_position_z in Hpos.
      destruct Hpos as [[Hrlt Hjge] | [Hreq Hjlt]].
      * (* r < k *)
        assert (scanned_has_upper_z rows k i).
        { unfold scanned_has_upper_z.
          exists r, j.
          split; auto.
          unfold scanned_char_z.
          repeat split; auto.
          unfold scanned_position_z; left; auto. }
        apply HsUpper in H0.
        lia.
      * (* r = k, j < i+1 *)
        assert (r = k) by lia. subst r.
        assert (j <= i) by lia.
        destruct (Z.eq_dec j i).
        { subst j. unfold upper_char_z in Hupper; lia. }
        { assert (j < i) by lia.
          assert (scanned_has_upper_z rows k i).
          { unfold scanned_has_upper_z.
            exists k, j.
            split; auto.
            unfold scanned_char_z.
            repeat split; auto.
            unfold scanned_position_z; right; auto.
            lia. }
          apply HsUpper in H0. lia. }
  - lia.
  - lia.
  - lia.
Abort.

(* Entailment witness 5_1: scan_state_z advance for lower char *)
Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_2 : check_dict_case_entail_wit_5_1_split_goal_2.
Proof.
  unfold check_dict_case_entail_wit_5_1_split_goal_2.
  intros.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Proof.
  unfold check_dict_case_entail_wit_5_1.
  intros.
Admitted.

(* Entailment witness 5_2: scan_state_z advance for upper char *)
Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : check_dict_case_entail_wit_5_2_split_goal_1.
Proof.
  unfold check_dict_case_entail_wit_5_2_split_goal_1.
  intros.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_2 : check_dict_case_entail_wit_5_2_split_goal_2.
Proof.
  unfold check_dict_case_entail_wit_5_2_split_goal_2.
  intros.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Proof.
  unfold check_dict_case_entail_wit_5_2.
  intros.
Admitted.

(* Entailment witness 6: scan_state_z advance past null terminator *)
Lemma proof_of_check_dict_case_entail_wit_6_split_goal_1 : check_dict_case_entail_wit_6_split_goal_1.
Proof.
  unfold check_dict_case_entail_wit_6_split_goal_1.
  intros.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6.
Proof.
  unfold check_dict_case_entail_wit_6.
  intros.
Admitted.

(* Entailment witness 7: CharPtrArray2 reassembly *)
Lemma proof_of_check_dict_case_entail_wit_7_split_goal_spatial : check_dict_case_entail_wit_7_split_goal_spatial.
Proof.
  unfold check_dict_case_entail_wit_7_split_goal_spatial.
  intros.
Admitted.

Lemma proof_of_check_dict_case_entail_wit_7 : check_dict_case_entail_wit_7.
Proof.
  unfold check_dict_case_entail_wit_7.
  intros.
Admitted.

(* Return witness 1: return 1 (uniform case) *)
Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Proof.
  unfold check_dict_case_return_wit_1.
  intros.
Admitted.

(* Return witness 2: return 0 (mixed case, lower branch) *)
Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  unfold check_dict_case_return_wit_2.
  intros.
Admitted.

(* Return witness 3: return 0 (mixed case, upper branch) *)
Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  unfold check_dict_case_return_wit_3.
  intros.
Admitted.

(* Return witness 4: return 0 (invalid char: 90 < c < 97) *)
Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof.
  unfold check_dict_case_return_wit_4.
  intros.
Admitted.

(* Return witness 5: return 0 (invalid char: c < 65) *)
Lemma proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5.
Proof.
  unfold check_dict_case_return_wit_5.
  intros.
Admitted.

(* Return witness 6: return 0 (invalid char: c > 122) *)
Lemma proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6.
Proof.
  unfold check_dict_case_return_wit_6.
  intros.
Admitted.

(* Return witness 7: return 0 (empty dict) *)
Lemma proof_of_check_dict_case_return_wit_7 : check_dict_case_return_wit_7.
Proof.
  unfold check_dict_case_return_wit_7.
  intros.
Admitted.