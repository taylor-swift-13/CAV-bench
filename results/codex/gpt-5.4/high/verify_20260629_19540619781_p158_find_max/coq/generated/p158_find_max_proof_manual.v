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
From SimpleC.EE.CAV.verify_20260629_19540619781_p158_find_max Require Import p158_find_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p158_find_max.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Local Open Scope sac.

Lemma proof_of_find_max_safety_wit_27 : find_max_safety_wit_27.
Proof.
  pre_process.
  split_pures.
  - unfold count_scan_state_158 in PreH8.
    destruct PreH8 as [Hjrange [_ [_ Hunique]]].
    subst unique.
    destruct PreH14 as [_ Hrows].
    specialize (Hrows i).
    assert (Hi : 0 <= i < words_size_pre) by lia.
    specialize (Hrows Hi).
    destruct Hrows as [_ [_ [_ [Hcount _]]]].
    specialize (Hcount j).
    assert (0 <= j <= string_lib.string_length (row_payload_z_158 (Znth i rows nil))) by
      (rewrite <- PreH7; lia).
    specialize (Hcount H).
    dump_pre_spatial; lia.
  - unfold count_scan_state_158 in PreH8.
    destruct PreH8 as [_ [_ [_ Hunique]]].
    subst unique.
    dump_pre_spatial; lia.
Qed.

Lemma proof_of_find_max_entail_wit_1 : find_max_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("seen")) 128).
  rewrite (IntArray.seg_empty (&("seen")) 0 0).
  cancel.
  entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_2 : find_max_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  unfold zeros.
  replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
  rewrite repeat_app. simpl. reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_3 : find_max_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  - assert (k = 128) by lia.
    subst k.
    rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full (&("seen")) 0 128 (zeros 128)).
    pose (seen_pre := (&("seen"))).
    change
      (IntArray.full (seen_pre + 0 * sizeof (INT)) (128 - 0) (zeros 128)
       |-- IntArray.full seen_pre 128 (zeros 128)).
    replace (seen_pre + 0 * sizeof (INT)) with seen_pre by
      (unfold seen_pre; lia).
    replace (128 - 0) with 128 by lia.
    entailer!.
  - unfold best_prefix_state_158.
    destruct PreH15 as [Hrows_len _].
    split; [rewrite Hrows_len; lia|].
    left; repeat split; lia.
Qed.

Lemma proof_of_find_max_entail_wit_4 : find_max_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  sep_apply IntArray.full_to_seg.
  sep_apply_l_atomic (IntArray.seg_split_to_seg (&("seen")) 0 0 128 (zeros 128)).
  - entailer!; lia.
  - replace (0 - 0) with 0 by lia.
    replace (128 - 0) with 128 by lia.
    change (sublist 0 0 (zeros 128)) with (@nil Z).
    rewrite (sublist_self (zeros 128) 128).
    2: {
      rewrite Zlength_correct.
      unfold zeros.
      rewrite repeat_length.
      lia.
    }
    sep_apply (IntArray.seg_to_undef_seg (&("seen")) 0 128 (zeros 128)).
    rewrite (IntArray.seg_empty (&("seen")) 0 0).
    entailer!.
    rewrite (IntArray.seg_empty (&("seen")) 0 0).
    entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_5 : find_max_entail_wit_5.
Proof.
  right.
  pre_process.
  entailer!.
  unfold zeros.
  replace (Z.to_nat (k + 1)) with (Z.to_nat k + 1)%nat by lia.
  rewrite repeat_app. simpl. reflexivity.
Qed.

Lemma proof_of_find_max_entail_wit_6 : find_max_entail_wit_6.
Proof.
  left.
  pre_process.
  assert (k = 128) by lia.
  subst k.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full (&("seen")) 0 128 (zeros 128)).
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i
    words_pre i words_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr.
    rewrite sizeof_ptr.
    change
      (CharPtrArray2.ElemArray.full row_ptr
         (Zlength (Znth i rows nil)) (Znth i rows nil))
      with
      (CharArray.full row_ptr (Zlength (Znth i rows nil))
         (Znth i rows nil)).
    replace (&("seen") + 0 * sizeof (INT)) with (&("seen")) by lia.
    replace (128 - 0) with 128 by lia.
    entailer!.
Qed.

Lemma proof_of_find_max_entail_wit_7 : find_max_entail_wit_7.
Proof.
  left.
  pre_process.
  pose proof PreH5 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hrows].
  specialize (Hrows i).
  assert (Hi : 0 <= i < words_size_pre) by lia.
  specialize (Hrows Hi).
  destruct Hrows as [Hrow _].
  assert (Hz : Zlength (Znth i rows nil) =
    string_length (row_payload_z_158 (Znth i rows nil)) + 1).
  { rewrite Hrow at 1. apply c_string_Zlength. }
  assert (Hpayload :
    row_payload_z_158 (c_string (row_payload_z_158 (Znth i rows nil))) =
    row_payload_z_158 (Znth i rows nil)).
  {
    set (payload := row_payload_z_158 (Znth i rows nil)).
    change (row_payload_z_158 (c_string payload) = payload).
    unfold row_payload_z_158, c_string, string_length.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    replace (Z.to_nat (Zlength payload + Z.succ 0 - 1)) with (length payload).
    2: { rewrite Zlength_correct; lia. }
    rewrite firstn_app.
    rewrite firstn_all.
    rewrite Nat.sub_diag.
    simpl. rewrite app_nil_r. reflexivity.
  }
  unfold store_string.
  entailer!.
  rewrite Hz.
  replace (Znth i rows nil)
    with (c_string (row_payload_z_158 (Znth i rows nil))) by
    (symmetry; exact Hrow).
  rewrite Hpayload.
  cancel.
Qed.

Lemma proof_of_find_max_entail_wit_8 : find_max_entail_wit_8.
Proof.
  right.
  pre_process.
  entailer!.
  - rewrite PreH1. unfold string_length. apply Zlength_nonneg.
  - unfold count_scan_state_158, string_lib.string_length.
    split.
    + split; [lia | apply Zlength_nonneg].
    + split.
      * unfold zeros. rewrite Zlength_correct, repeat_length. lia.
      * split.
        { intros c Hc. left. split.
          - unfold zeros. rewrite Znth_repeat by lia. reflexivity.
          - intros Hseen. unfold byte_seen_158 in Hseen.
            destruct Hseen as [_ [p [Hp _]]]. lia. }
        { simpl. reflexivity. }
Qed.

Lemma proof_of_find_max_entail_wit_9 : find_max_entail_wit_9.
Proof.
  right.
  pre_process.
  pose proof PreH11 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hrows].
  assert (Hi : 0 <= i < words_size_pre) by lia.
  specialize (Hrows i Hi).
  destruct Hrows as [_ [Hvalid _]].
  unfold valid_string, all_ascii in Hvalid.
  destruct Hvalid as [Hascii _].
  unfold string_length in PreH7.
  entailer!.
  - assert (Hj : 0 <= j < Zlength (row_payload_z_158 (Znth i rows nil))) by
      (rewrite <- PreH7; lia).
    apply c_string_Znth_inside.
    unfold string_length.
    exact Hj.
  - assert (Hj : 0 <= j < Zlength (row_payload_z_158 (Znth i rows nil))).
    {
      rewrite <- PreH7.
      lia.
    }
    rewrite c_string_Znth_inside by (unfold string_length; exact Hj).
    specialize (Hascii j Hj).
    lia.
  - assert (Hj : 0 <= j < Zlength (row_payload_z_158 (Znth i rows nil))).
    {
      rewrite <- PreH7.
      lia.
    }
    rewrite c_string_Znth_inside by (unfold string_length; exact Hj).
    specialize (Hascii j Hj).
    lia.
Qed.

Lemma proof_of_find_max_entail_wit_10_1 : find_max_entail_wit_10_1.
Proof.
  right.
  pre_process.
  pose (row := Znth i rows nil).
  pose (payload := row_payload_z_158 row).
  pose (pref := firstn (Z.to_nat j) payload).
  pose proof PreH14 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hrows].
  assert (Hi : 0 <= i < words_size_pre) by lia.
  specialize (Hrows i Hi).
  destruct Hrows as [_ [Hvalid _]].
  unfold valid_string, all_ascii in Hvalid.
  destruct Hvalid as [Hascii _].
  unfold string_length in PreH7.
  assert (Hjlen_nat : (Z.to_nat j < length payload)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    unfold payload, row.
    rewrite <- PreH7.
    lia.
  }
  assert (Hlen_pref : length pref = Z.to_nat j).
  {
    unfold pref.
    rewrite firstn_length.
    rewrite Nat.min_l.
    - reflexivity.
    - apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      unfold payload, row.
      rewrite <- PreH7.
      lia.
  }
  assert (Hall_pref : forall z, In z pref -> 0 <= z < 128).
  {
    intros z Hz.
    apply In_nth with (d := 0) in Hz.
    destruct Hz as [n [Hnlen Hnth]].
    specialize (Hascii (Z.of_nat n)).
    assert (Hnrange : 0 <= Z.of_nat n < Zlength payload).
    {
      rewrite Zlength_correct.
      lia.
    }
    specialize (Hascii Hnrange).
    unfold pref in Hnth.
    rewrite nth_firstn in Hnth.
    destruct (Nat.ltb n (Z.to_nat j)) eqn:Hltb in Hnth.
    - unfold Znth in Hascii.
      rewrite Nat2Z.id in Hascii.
      unfold payload, row in Hnth.
      assert (Hz : z = nth n (row_payload_z_158 (Znth i rows nil)) 0) by
        (symmetry; exact Hnth).
      rewrite Hz.
      destruct Hascii as [Hlo Hhi].
      split; [exact Hlo |].
      eapply Z.le_lt_trans; [exact Hhi | lia].
    - apply Nat.ltb_ge in Hltb.
      rewrite Hlen_pref in Hnlen.
      lia.
  }
  assert (Hcount_nodup :
    forall l,
      (forall z, In z l -> 0 <= z < 128) ->
      count_unique_chars (string_of_list_z_158 l) = length (nodup Z.eq_dec l)).
  {
    intros l.
    induction l as [|x xs IH]; intros Hall; simpl.
    - reflexivity.
    - rewrite IH by (intros z Hz; apply Hall; right; exact Hz).
      assert (Hcontainsb :
        string_contains (ascii_of_z_158 x) (string_of_list_z_158 xs) =
        if in_dec Z.eq_dec x xs then true else false).
      {
        induction xs as [|y ys IHxs]; simpl.
        - reflexivity.
        - assert (Hx : 0 <= x < 128) by (apply Hall; simpl; auto).
          assert (Hy : 0 <= y < 128) by (apply Hall; simpl; auto).
          destruct (Z.eq_dec x y) as [Hxy | Hxy].
          + subst y.
            rewrite Ascii.eqb_refl.
            destruct (in_dec Z.eq_dec x ys) as [Hin | Hnin].
            * destruct (in_dec Z.eq_dec x (x :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
            * destruct (in_dec Z.eq_dec x (x :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
          + assert (Heqfalse : (ascii_of_z_158 x =? ascii_of_z_158 y)%char = false).
            {
              apply Ascii.eqb_neq.
              intro Heq.
              apply Hxy.
              apply (f_equal nat_of_ascii) in Heq.
              unfold ascii_of_z_158 in Heq.
              rewrite !nat_ascii_embedding in Heq by lia.
              lia.
            }
            rewrite Heqfalse, IHxs.
            2: {
              intros z Hz.
              apply Hall.
              simpl. right. right. exact Hz.
            }
            destruct (in_dec Z.eq_dec x ys) as [Hin | Hnin].
            * destruct (in_dec Z.eq_dec x (y :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
            * destruct (in_dec Z.eq_dec x (y :: ys)) as [Hin' | Hnin'].
              { destruct Hin' as [Hcontra | Hcontra]; contradiction. }
              { reflexivity. }
      }
      rewrite Hcontainsb.
      destruct (in_dec Z.eq_dec x xs); reflexivity.
  }
  assert (Hin_byte : forall c, In c pref -> byte_seen_158 row j c).
  {
    intros c Hin.
    unfold byte_seen_158.
    split.
    - apply Hall_pref in Hin. lia.
    - apply In_nth with (d := 0) in Hin.
      destruct Hin as [n [Hnlen Hnth]].
      exists (Z.of_nat n).
      split.
      + rewrite Hlen_pref in Hnlen.
        split; [lia |].
        rewrite <- Z2Nat.id with (z := j) by lia.
        lia.
      + unfold pref in Hnth.
        rewrite nth_firstn in Hnth.
        destruct (Nat.ltb n (Z.to_nat j)) eqn:Hltb in Hnth.
        2: {
          apply Nat.ltb_ge in Hltb.
          rewrite Hlen_pref in Hnlen.
          lia.
        }
        unfold Znth.
        exact Hnth.
  }
  assert (Hbyte_in : forall c, byte_seen_158 row j c -> In c pref).
  {
    intros c Hseen.
    unfold byte_seen_158 in Hseen.
    destruct Hseen as [_ [p [Hp Hpz]]].
    assert (Hnth : nth (Z.to_nat p) pref 0 = c).
    {
      unfold pref.
      rewrite nth_firstn.
      destruct (Nat.ltb (Z.to_nat p) (Z.to_nat j)) eqn:Hltb.
      - unfold Znth in Hpz. exact Hpz.
      - apply Nat.ltb_ge in Hltb. lia.
    }
    rewrite <- Hnth.
    apply nth_In.
    rewrite Hlen_pref.
    lia.
  }
  assert (Hpref_app : firstn (Z.to_nat (j + 1)) payload = pref ++ [ch]).
  {
    assert (Hskip :
      skipn (Z.to_nat j) payload = ch :: skipn (S (Z.to_nat j)) payload).
    {
      destruct (skipn (Z.to_nat j) payload) as [|a t] eqn:Hskip_eq.
      - exfalso.
        pose proof (f_equal (@length Z) Hskip_eq) as Hlen_skip.
        rewrite skipn_length in Hlen_skip.
        simpl in Hlen_skip.
        lia.
      - assert (Ha : a = ch).
        {
          assert (Hnth0 : nth 0 (skipn (Z.to_nat j) payload) 0 = nth (Z.to_nat j) payload 0).
          { rewrite nth_skipn. rewrite Nat.add_0_r. reflexivity. }
          rewrite Hskip_eq in Hnth0.
          simpl in Hnth0.
          rewrite <- PreH9 in Hnth0.
          exact Hnth0.
        }
        subst a.
        reflexivity.
    }
    unfold pref.
    rewrite <- firstn_skipn with (n := Z.to_nat j) (l := payload) at 1.
    rewrite Hskip at 1.
    rewrite Hlen_pref.
    replace (Z.to_nat (j + 1)) with (length (firstn (Z.to_nat j) payload) + 1)%nat by lia.
    rewrite firstn_app_2.
    simpl.
    reflexivity.
  }
  destruct PreH8 as [Hjrange [Hseen_len [Hseen_rel Hunique]]].
  entailer!.
  split.
  - lia.
  - split.
    + rewrite Zlength_replace_Znth.
      exact Hseen_len.
    + split.
      * intros c Hc.
        destruct (Z.eq_dec c ch) as [-> | Hneq].
        { right.
          split.
          - rewrite Znth_replace_Znth_Same by lia.
            reflexivity.
          - unfold byte_seen_158.
            split; [lia |].
            exists j.
            split; [lia | exact PreH9]. }
        { specialize (Hseen_rel c Hc).
          destruct Hseen_rel as [[Hzero Hnotseen] | [Hone Hseen]].
          - left.
            split.
            + rewrite Znth_replace_Znth_Diff by lia.
              exact Hzero.
            + intro Hseen'.
              unfold byte_seen_158 in Hseen'.
              destruct Hseen' as [_ [p [Hp Hpz]]].
              destruct (Z_lt_ge_dec p j).
              * apply Hnotseen.
                unfold byte_seen_158.
                split; [lia |].
                exists p.
                split; [lia | exact Hpz].
              * assert (p = j) by lia.
                subst p.
                apply Hneq.
                rewrite PreH9 in Hpz.
                exact Hpz.
          - right.
            split.
            + rewrite Znth_replace_Znth_Diff by lia.
              exact Hone.
            + unfold byte_seen_158 in *.
              destruct Hseen as [Hcr [p [Hp Hpz]]].
              split; [exact Hcr |].
              exists p.
              split; [lia | exact Hpz]. }
      * assert (Hfresh : ~ In ch pref).
        {
          specialize (Hseen_rel ch).
          assert (Hch : 0 <= ch < 128) by lia.
          specialize (Hseen_rel Hch).
          destruct Hseen_rel as [[_ Hnotseen] | [Hone _]].
          - intro Hin.
            apply Hnotseen.
            apply Hin_byte.
            exact Hin.
          - rewrite PreH1 in Hone.
            discriminate.
        }
        rewrite Hunique.
        rewrite Hpref_app.
        rewrite Hcount_nodup.
        2: {
          intros z Hz.
          rewrite in_app_iff in Hz.
          simpl in Hz.
          destruct Hz as [Hin | [-> | []]].
          - apply Hall_pref; exact Hin.
          - lia.
        }
        rewrite Hcount_nodup with (l := pref); [| exact Hall_pref].
        assert (Hlen_nodup :
          length (nodup Z.eq_dec (pref ++ [ch])) = S (length (nodup Z.eq_dec pref))).
        {
          assert (Hnd_rhs : NoDup (nodup Z.eq_dec pref ++ [ch])).
          {
            apply NoDup_app.
            - apply NoDup_nodup.
            - constructor; [intro Hin; contradiction | constructor].
            - intros a Ha Ha2.
              simpl in Ha2.
              destruct Ha2 as [Ha2 | []].
              subst a.
              rewrite nodup_In in Ha.
              contradiction.
          }
          assert (Hincl1 : incl (nodup Z.eq_dec (pref ++ [ch])) (nodup Z.eq_dec pref ++ [ch])).
          {
            intros a Ha.
            rewrite nodup_In in Ha.
            rewrite in_app_iff in Ha.
            destruct Ha as [Hin | Hin].
            - rewrite in_app_iff.
              left.
              rewrite nodup_In.
              exact Hin.
            - simpl in Hin.
              destruct Hin as [-> | []].
              rewrite in_app_iff.
              right.
              simpl; auto.
          }
          assert (Hincl2 : incl (nodup Z.eq_dec pref ++ [ch]) (nodup Z.eq_dec (pref ++ [ch]))).
          {
            intros a Ha.
            rewrite nodup_In.
            rewrite in_app_iff.
            rewrite in_app_iff in Ha.
            destruct Ha as [Hin | Hin].
            - left.
              rewrite nodup_In in Hin.
              exact Hin.
            - simpl in Hin.
              destruct Hin as [-> | []].
              right.
              simpl; auto.
          }
          apply Nat.le_antisymm.
          - apply NoDup_incl_length.
            + apply NoDup_nodup.
            + exact Hincl1.
          - apply le_n_S.
            apply NoDup_incl_length.
            + exact Hnd_rhs.
            + exact Hincl2.
        }
        rewrite Hlen_nodup.
        lia.
Qed.

Lemma proof_of_find_max_entail_wit_10_2 : find_max_entail_wit_10_2.
Proof.
  right.
  pre_process.
  pose (row := Znth i rows nil).
  pose (payload := row_payload_z_158 row).
  pose (pref := firstn (Z.to_nat j) payload).
  pose proof PreH14 as Hwf.
  unfold rows_well_formed_158 in Hwf.
  destruct Hwf as [_ Hrows].
  assert (Hi : 0 <= i < words_size_pre) by lia.
  specialize (Hrows i Hi).
  destruct Hrows as [_ [Hvalid _]].
  unfold valid_string, all_ascii in Hvalid.
  destruct Hvalid as [Hascii _].
  assert (Hjlen_nat : (Z.to_nat j < length payload)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    unfold payload, row.
    rewrite <- PreH7.
    lia.
  }
  assert (Hlen_pref : length pref = Z.to_nat j).
  {
    unfold pref.
    rewrite firstn_length.
    rewrite Nat.min_l.
    - reflexivity.
    - apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      unfold payload, row.
      rewrite <- PreH7.
      lia.
  }
  assert (Hall_pref : forall z, In z pref -> 0 <= z < 128).
  {
    intros z Hz.
    apply In_nth with (d := 0) in Hz.
    destruct Hz as [n [Hnlen Hnth]].
    specialize (Hascii (Z.of_nat n)).
    assert (Hnrange : 0 <= Z.of_nat n < Zlength payload).
    {
      rewrite Zlength_correct.
      lia.
    }
    specialize (Hascii Hnrange).
    unfold pref in Hnth.
    rewrite nth_firstn in Hnth.
    destruct (Nat.ltb n (Z.to_nat j)) eqn:Hltb in Hnth.
    - unfold Znth in Hascii.
      rewrite Nat2Z.id in Hascii.
      unfold payload, row in Hnth.
      assert (Hz : z = nth n (row_payload_z_158 (Znth i rows nil)) 0) by
        (symmetry; exact Hnth).
      rewrite Hz.
      destruct Hascii as [Hlo Hhi].
      split; [exact Hlo |].
      eapply Z.le_lt_trans; [exact Hhi | lia].
    - apply Nat.ltb_ge in Hltb.
      rewrite Hlen_pref in Hnlen.
      lia.
  }
  assert (Hcount_nodup :
    forall l,
      (forall z, In z l -> 0 <= z < 128) ->
      count_unique_chars (string_of_list_z_158 l) = length (nodup Z.eq_dec l)).
  {
    intros l.
    induction l as [|x xs IH]; intros Hall; simpl.
    - reflexivity.
    - rewrite IH by (intros z Hz; apply Hall; right; exact Hz).
      assert (Hcontainsb :
        string_contains (ascii_of_z_158 x) (string_of_list_z_158 xs) =
        if in_dec Z.eq_dec x xs then true else false).
      {
        induction xs as [|y ys IHxs]; simpl.
        - reflexivity.
        - assert (Hx : 0 <= x < 128) by (apply Hall; simpl; auto).
          assert (Hy : 0 <= y < 128) by (apply Hall; simpl; auto).
          destruct (Z.eq_dec x y) as [Hxy | Hxy].
          + subst y.
            rewrite Ascii.eqb_refl.
            destruct (in_dec Z.eq_dec x ys) as [Hin | Hnin].
            * destruct (in_dec Z.eq_dec x (x :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
            * destruct (in_dec Z.eq_dec x (x :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
          + assert (Heqfalse : (ascii_of_z_158 x =? ascii_of_z_158 y)%char = false).
            {
              apply Ascii.eqb_neq.
              intro Heq.
              apply Hxy.
              apply (f_equal nat_of_ascii) in Heq.
              unfold ascii_of_z_158 in Heq.
              rewrite !nat_ascii_embedding in Heq by lia.
              lia.
            }
            rewrite Heqfalse, IHxs.
            2: {
              intros z Hz.
              apply Hall.
              simpl. right. right. exact Hz.
            }
            destruct (in_dec Z.eq_dec x ys) as [Hin | Hnin].
            * destruct (in_dec Z.eq_dec x (y :: ys)) as [Hin' | Hnin']; [reflexivity | contradiction].
            * destruct (in_dec Z.eq_dec x (y :: ys)) as [Hin' | Hnin'].
              { destruct Hin' as [Hcontra | Hcontra]; contradiction. }
              { reflexivity. }
      }
      rewrite Hcontainsb.
      destruct (in_dec Z.eq_dec x xs); reflexivity.
  }
  assert (Hin_byte : forall c, In c pref -> byte_seen_158 row j c).
  {
    intros c Hin.
    unfold byte_seen_158.
    split.
    - apply Hall_pref in Hin. lia.
    - apply In_nth with (d := 0) in Hin.
      destruct Hin as [n [Hnlen Hnth]].
      exists (Z.of_nat n).
      split.
      + rewrite Hlen_pref in Hnlen.
        split; [lia |].
        rewrite <- Z2Nat.id with (z := j) by lia.
        lia.
      + unfold pref in Hnth.
        rewrite nth_firstn in Hnth.
        destruct (Nat.ltb n (Z.to_nat j)) eqn:Hltb in Hnth.
        2: {
          apply Nat.ltb_ge in Hltb.
          rewrite Hlen_pref in Hnlen.
          lia.
        }
        unfold Znth.
        exact Hnth.
  }
  assert (Hbyte_in : forall c, byte_seen_158 row j c -> In c pref).
  {
    intros c Hseen.
    unfold byte_seen_158 in Hseen.
    destruct Hseen as [_ [p [Hp Hpz]]].
    assert (Hnth : nth (Z.to_nat p) pref 0 = c).
    {
      unfold pref.
      rewrite nth_firstn.
      destruct (Nat.ltb (Z.to_nat p) (Z.to_nat j)) eqn:Hltb.
      - unfold Znth in Hpz. exact Hpz.
      - apply Nat.ltb_ge in Hltb. lia.
    }
    rewrite <- Hnth.
    apply nth_In.
    rewrite Hlen_pref.
    lia.
  }
  assert (Hpref_app : firstn (Z.to_nat (j + 1)) payload = pref ++ [ch]).
  {
    assert (Hskip :
      skipn (Z.to_nat j) payload = ch :: skipn (S (Z.to_nat j)) payload).
    {
      destruct (skipn (Z.to_nat j) payload) as [|a t] eqn:Hskip_eq.
      - exfalso.
        pose proof (f_equal (@length Z) Hskip_eq) as Hlen_skip.
        rewrite skipn_length in Hlen_skip.
        simpl in Hlen_skip.
        lia.
      - assert (Ha : a = ch).
        {
          assert (Hnth0 : nth 0 (skipn (Z.to_nat j) payload) 0 = nth (Z.to_nat j) payload 0).
          { rewrite nth_skipn. rewrite Nat.add_0_r. reflexivity. }
          rewrite Hskip_eq in Hnth0.
          simpl in Hnth0.
          rewrite <- PreH9 in Hnth0.
          exact Hnth0.
        }
        subst a.
        reflexivity.
    }
    unfold pref.
    rewrite <- firstn_skipn with (n := Z.to_nat j) (l := payload) at 1.
    rewrite Hskip at 1.
    rewrite Hlen_pref.
    replace (Z.to_nat (j + 1)) with (length (firstn (Z.to_nat j) payload) + 1)%nat by lia.
    rewrite firstn_app_2.
    simpl.
    reflexivity.
  }
  destruct PreH8 as [Hjrange [Hseen_len [Hseen_rel Hunique]]].
  entailer!.
  split.
  - lia.
  - split.
    + exact Hseen_len.
    + split.
      * intros c Hc.
        destruct (Z.eq_dec c ch) as [-> | Hneq].
        { specialize (Hseen_rel ch).
          assert (Hch : 0 <= ch < 128) by lia.
          specialize (Hseen_rel Hch).
          destruct Hseen_rel as [[Hzero _] | [Hone Hseen]].
          - rewrite PreH1 in Hzero.
            contradiction.
          - right.
            split.
            + exact Hone.
            + unfold byte_seen_158 in *.
              destruct Hseen as [Hcr [p [Hp Hpz]]].
              split; [exact Hcr |].
              exists p.
              split; [lia | exact Hpz]. }
        { specialize (Hseen_rel c Hc).
          destruct Hseen_rel as [[Hzero Hnotseen] | [Hone Hseen]].
          - left.
            split.
            + exact Hzero.
            + intro Hseen'.
              unfold byte_seen_158 in Hseen'.
              destruct Hseen' as [_ [p [Hp Hpz]]].
              destruct (Z_lt_ge_dec p j).
              * apply Hnotseen.
                unfold byte_seen_158.
                split; [lia |].
                exists p.
                split; [lia | exact Hpz].
              * assert (p = j) by lia.
                subst p.
                apply Hneq.
                rewrite PreH9 in Hpz.
                exact Hpz.
          - right.
            split.
            + exact Hone.
            + unfold byte_seen_158 in *.
              destruct Hseen as [Hcr [p [Hp Hpz]]].
              split; [exact Hcr |].
              exists p.
              split; [lia | exact Hpz]. }
      * specialize (Hseen_rel ch).
        assert (Hch : 0 <= ch < 128) by lia.
        specialize (Hseen_rel Hch).
        destruct Hseen_rel as [[Hzero _] | [Hone Hseen]].
        -- rewrite PreH1 in Hzero.
           contradiction.
        -- assert (Hin : In ch pref) by (apply Hbyte_in; exact Hseen).
           rewrite Hunique.
           rewrite Hpref_app.
           rewrite Hcount_nodup.
           2: {
             intros z Hz.
             rewrite in_app_iff in Hz.
             simpl in Hz.
             destruct Hz as [Hin' | [-> | []]].
             - apply Hall_pref; exact Hin'.
             - lia.
           }
           rewrite Hcount_nodup with (l := pref); [| exact Hall_pref].
           assert (Hlen_nodup :
             length (nodup Z.eq_dec (pref ++ [ch])) = length (nodup Z.eq_dec pref)).
           {
             assert (Hincl1 : incl (nodup Z.eq_dec (pref ++ [ch])) (nodup Z.eq_dec pref)).
             {
               intros a Ha.
               rewrite nodup_In in Ha.
               rewrite nodup_In.
               rewrite in_app_iff in Ha.
               destruct Ha as [Hin' | Hin'].
               - exact Hin'.
               - simpl in Hin'.
                 destruct Hin' as [-> | []].
                 exact Hin.
             }
             assert (Hincl2 : incl (nodup Z.eq_dec pref) (nodup Z.eq_dec (pref ++ [ch]))).
             {
               intros a Ha.
               rewrite nodup_In in Ha.
               rewrite nodup_In.
               rewrite in_app_iff.
               left.
               exact Ha.
             }
             apply Nat.le_antisymm.
             - apply NoDup_incl_length.
               + apply NoDup_nodup.
               + exact Hincl1.
             - apply NoDup_incl_length.
               + apply NoDup_nodup.
               + exact Hincl2.
           }
           rewrite Hlen_nodup.
           lia.
Qed.

Lemma proof_of_find_max_entail_wit_11 : find_max_entail_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_12 : find_max_entail_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_13_1 : find_max_entail_wit_13_1.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_13_2 : find_max_entail_wit_13_2.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_13_3 : find_max_entail_wit_13_3.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_13_4 : find_max_entail_wit_13_4.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_13_5 : find_max_entail_wit_13_5.
Proof. pre_process. Qed.

Lemma proof_of_find_max_entail_wit_14 : find_max_entail_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_find_max_return_wit_1 : find_max_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_find_max_partial_solve_wit_4_pure : find_max_partial_solve_wit_4_pure.
Proof. pre_process. Qed.

Lemma proof_of_find_max_partial_solve_wit_7_pure : find_max_partial_solve_wit_7_pure.
Proof. pre_process. Qed.
