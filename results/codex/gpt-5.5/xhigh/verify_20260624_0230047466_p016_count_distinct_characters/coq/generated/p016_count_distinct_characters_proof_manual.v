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
From SimpleC.EE.CAV.verify_20260624_0230047466_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold count_distinct_lower_upto, distinct_lower_prefix.
    unfold sublist.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  assert (HZnth_i : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_i in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      unfold lower, is_upper_zb.
      destruct (Z.leb_spec 65 (Znth i l 0)); [|lia].
      destruct (Z.leb_spec (Znth i l 0) 90); [|lia].
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state.
      split.
      * left; reflexivity.
      * split.
        -- unfold lower, is_upper_zb.
           destruct (Z.leb_spec 65 (Znth i l 0)); [|lia].
           destruct (Z.leb_spec (Znth i l 0) 90); [|lia].
           reflexivity.
        -- split.
           ++ intro Hbad; discriminate.
           ++ intros _ k Hk; lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  assert (HZnth_i : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_i in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      unfold lower, is_upper_zb.
      destruct (Z.leb_spec 65 (Znth i l 0)); [lia|].
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state.
      split.
      * left; reflexivity.
      * split.
        -- unfold lower, is_upper_zb.
           destruct (Z.leb_spec 65 (Znth i l 0)); [lia|].
           reflexivity.
        -- split.
           ++ intro Hbad; discriminate.
           ++ intros _ k Hk; lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  assert (HZnth_i : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_i in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    + dump_pre_spatial.
      unfold lower, is_upper_zb.
      destruct (Z.leb_spec 65 (Znth i l 0)); [|lia].
      destruct (Z.leb_spec (Znth i l 0) 90); [lia|].
      reflexivity.
    + dump_pre_spatial.
      unfold lower_seen_state.
      split.
      * left; reflexivity.
      * split.
        -- unfold lower, is_upper_zb.
           destruct (Z.leb_spec 65 (Znth i l 0)); [|lia].
           destruct (Z.leb_spec (Znth i l 0) 90); [lia|].
           reflexivity.
        -- split.
           ++ intro Hbad; discriminate.
           ++ intros _ k Hk; lia.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Proof.
  pre_process.
  assert (HZnth_j : Znth j (l ++ 0 :: nil) 0 = Znth j l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_j in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold lower, is_upper_zb.
    destruct (Z.leb_spec 65 (Znth j l 0)); [|lia].
    destruct (Z.leb_spec (Znth j l 0) 90); [|lia].
    reflexivity.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Proof.
  pre_process.
  assert (HZnth_j : Znth j (l ++ 0 :: nil) 0 = Znth j l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_j in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold lower, is_upper_zb.
    destruct (Z.leb_spec 65 (Znth j l 0)); [lia|].
    reflexivity.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Proof.
  pre_process.
  assert (HZnth_j : Znth j (l ++ 0 :: nil) 0 = Znth j l 0).
  { rewrite app_Znth1; lia. }
  rewrite HZnth_j in *.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold lower, is_upper_zb.
    destruct (Z.leb_spec 65 (Znth j l 0)); [|lia].
    destruct (Z.leb_spec (Znth j l 0) 90); [lia|].
    reflexivity.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold lower_seen_state.
    split.
    + right; reflexivity.
    + split.
      * assumption.
      * split;
          [ intro Hseen1_unused;
            exists j;
            split; [lia|];
            match goal with
            | Hdc : d = c, Hd : d = lower (Znth j l 0) |- _ =>
                rewrite <- Hd; exact Hdc
            end
          | intro Hbad; discriminate ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    match goal with
    | Hstate : lower_seen_state j i l c seen |- _ =>
        unfold lower_seen_state in Hstate;
        destruct Hstate as [Hseen [Hc [Hseen1 Hseen0]]]
    end.
    unfold lower_seen_state.
    split.
    + exact Hseen.
    + split.
      * exact Hc.
      * split;
          [ intro Hs1;
            destruct (Hseen1 Hs1) as [k [Hkrange Hkeq]];
            exists k;
            split; [lia|assumption]
          | intro Hs0;
            intros k Hkrange;
            destruct (Z_lt_ge_dec k j) as [Hlt | Hge];
            [ apply (Hseen0 Hs0); lia
            | assert (k = j) by lia;
              subst k;
              match goal with
              | Hneq : d <> c, Hd : d = lower (Znth j l 0) |- _ =>
                  rewrite <- Hd; exact Hneq
              end ] ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_6 : p016_count_distinct_characters_entail_wit_6.
Proof.
  pre_process.
  assert (Hmem_iff : forall x xs, mem_zb x xs = true <-> In x xs).
  {
    intros x xs.
    induction xs as [|y ys IH]; simpl.
    - split; intros Hempty; [discriminate|contradiction].
    - destruct (Z.eqb_spec x y) as [Heq|Hneq].
      + subst y.
        split; intros _; [left; reflexivity|reflexivity].
      + rewrite IH.
        split; intros Hcase.
        * right; exact Hcase.
        * destruct Hcase as [Heq_xy|Hin_tail]; [congruence|exact Hin_tail].
  }
  assert (Hadd_unique_in :
    forall y x seen, In y (add_unique x seen) <-> In y seen \/ y = x).
  {
    intros y x acc.
    unfold add_unique.
    destruct (mem_zb x acc) eqn:Hmem.
    - apply Hmem_iff in Hmem.
      split; intro Hadd.
      + left; exact Hadd.
      + destruct Hadd as [Hin_seen|Heq_yx]; [exact Hin_seen|subst y; exact Hmem].
    - split; intro Hadd.
      + simpl in Hadd.
        destruct Hadd as [Heq_xy|Hin_seen]; [right; symmetry; exact Heq_xy|left; exact Hin_seen].
      + simpl.
        destruct Hadd as [Hin_seen|Heq_yx]; [right; exact Hin_seen|left; symmetry; exact Heq_yx].
  }
  assert (Hcollect_in :
    forall y seen xs,
      In y (collect_lower seen xs) <->
      In y seen \/ exists x, In x xs /\ y = lower x).
  {
    intros y acc xs.
    revert acc.
    induction xs as [|x xs IH]; intros acc; simpl.
    - split; intro Hcollect.
      + left; exact Hcollect.
      + destruct Hcollect as [Hin_seen|[z [[] _]]]; exact Hin_seen.
    - rewrite IH.
      rewrite Hadd_unique_in.
      split; intro Hcollect.
      + destruct Hcollect as [[Hin|Hy]|[z [Hz Hy]]].
        * left; exact Hin.
        * right; exists x; split; [left; reflexivity|exact Hy].
        * right; exists z; split; [right; exact Hz|exact Hy].
      + destruct Hcollect as [Hin|[z [[Hz|Hz] Hy]]].
        * left; left; exact Hin.
        * subst z; left; right; exact Hy.
        * right; exists z; split; [exact Hz|exact Hy].
  }
  assert (Hcollect_app :
    forall seen xs ys,
      collect_lower seen (xs ++ ys) = collect_lower (collect_lower seen xs) ys).
  {
    intros acc xs.
    revert acc.
    induction xs as [|x xs IH]; intros acc ys; simpl.
    - reflexivity.
    - apply IH.
  }
  assert (HIn_sublist0 :
    forall x hi xs,
      0 <= hi <= Zlength xs ->
      In x (sublist 0 hi xs) ->
      exists k, 0 <= k < hi /\ x = Znth k xs 0).
  {
    intros x hi xs Hrange Hin.
    apply In_nth with (d := 0) in Hin.
    destruct Hin as [n [Hn Hnth]].
    assert (Hn_range : 0 <= Z.of_nat n < hi).
    {
      rewrite sublist_length in Hn by lia.
      lia.
    }
    exists (Z.of_nat n).
    split.
    - exact Hn_range.
    - rewrite <- (Znth_sublist0 0 (Z.of_nat n) hi xs) by lia.
      unfold Znth.
      rewrite Nat2Z.id.
      symmetry; exact Hnth.
  }
  assert (HZnth_in_sublist0 :
    forall k hi xs,
      0 <= k < hi ->
      hi <= Zlength xs ->
      In (Znth k xs 0) (sublist 0 hi xs)).
  {
    intros k hi xs Hkrange Hhi.
    rewrite <- (Znth_sublist0 0 k hi xs) by lia.
    unfold Znth.
    apply nth_In.
    rewrite sublist_length by lia.
    lia.
  }
  assert (Hcount_new :
    forall xs idx,
      0 <= idx < Zlength xs ->
      (forall k, 0 <= k < idx ->
        lower (Znth k xs 0) <> lower (Znth idx xs 0)) ->
      count_distinct_lower_upto (idx + 1) xs =
      count_distinct_lower_upto idx xs + 1).
  {
    intros xs idx Hidx Hfresh.
    unfold count_distinct_lower_upto, distinct_lower_prefix.
    rewrite (sublist_split 0 (idx + 1) idx xs) by lia.
    rewrite (sublist_single 0 idx xs) by lia.
    rewrite Hcollect_app.
    simpl.
    unfold add_unique.
    destruct (mem_zb (lower (Znth idx xs 0))
                     (collect_lower nil (sublist 0 idx xs))) eqn:Hmem.
    - apply Hmem_iff in Hmem.
      rewrite Hcollect_in in Hmem.
      destruct Hmem as [Hin_nil|[x [Hin_x Hx]]].
      + contradiction.
      + destruct (HIn_sublist0 x idx xs) as [k [Hkrange Hxval]]; [lia|exact Hin_x|].
        subst x.
        specialize (Hfresh k Hkrange).
        congruence.
    - simpl.
      lia.
  }
  assert (Hcount_seen :
    forall xs idx,
      0 <= idx < Zlength xs ->
      (exists k, 0 <= k < idx /\
        lower (Znth k xs 0) = lower (Znth idx xs 0)) ->
      count_distinct_lower_upto (idx + 1) xs =
      count_distinct_lower_upto idx xs).
  {
    intros xs idx Hidx [k [Hkrange Hkeq]].
    unfold count_distinct_lower_upto, distinct_lower_prefix.
    rewrite (sublist_split 0 (idx + 1) idx xs) by lia.
    rewrite (sublist_single 0 idx xs) by lia.
    rewrite Hcollect_app.
    simpl.
    unfold add_unique.
    destruct (mem_zb (lower (Znth idx xs 0))
                     (collect_lower nil (sublist 0 idx xs))) eqn:Hmem.
    - reflexivity.
    - assert (Hin_collect :
        In (lower (Znth idx xs 0)) (collect_lower nil (sublist 0 idx xs))).
      {
        rewrite Hcollect_in.
        right.
        exists (Znth k xs 0).
        split.
        - apply HZnth_in_sublist0; lia.
        - symmetry; exact Hkeq.
      }
      apply Hmem_iff in Hin_collect.
      rewrite Hmem in Hin_collect.
      discriminate.
  }
  assert (Hj_eq_i : j = i) by lia.
  subst j.
  match goal with
  | Hstate : lower_seen_state i i l c seen |- _ =>
      pose proof Hstate as Hstate_copy;
      unfold lower_seen_state in Hstate_copy;
      destruct Hstate_copy as [Hseen_cases [Hc_state [Hseen1_state Hseen0_state]]]
  end.
  destruct Hseen_cases as [Hseen0 | Hseen1].
  - Left.
    split_pure_spatial.
    + cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    + split_pures;
        try solve [dump_pre_spatial; lia |
                   dump_pre_spatial; assumption |
                   dump_pre_spatial; intro Hbad; lia].
      dump_pre_spatial.
      intro Hseen0_unused.
      match goal with
      | Hcount : count = count_distinct_lower_upto i l |- _ =>
          rewrite Hcount;
          apply Hcount_new; [lia|]
      end.
      intros k Hkrange.
      rewrite <- Hc_state.
      apply (Hseen0_state Hseen0); exact Hkrange.
  - Right.
    split_pure_spatial.
    + cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    + split_pures;
        try solve [dump_pre_spatial; lia |
                   dump_pre_spatial; assumption |
                   dump_pre_spatial; intro Hbad; lia].
      dump_pre_spatial.
      intro Hseen1_unused.
      match goal with
      | Hcount : count = count_distinct_lower_upto i l |- _ =>
          rewrite Hcount;
          apply Hcount_seen; [lia|]
      end.
      destruct (Hseen1_state Hseen1) as [k [Hkrange Hkeq]].
      exists k.
      split; [exact Hkrange|].
      rewrite <- Hc_state.
      exact Hkeq.
Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold problem_16_spec.
    match goal with
    | Hcount : count = count_distinct_lower_upto len l |- _ =>
        rewrite Hcount
    end.
    unfold count_distinct_lower_upto, distinct_lower_prefix.
    rewrite (sublist_self l len) by lia.
    rewrite Zlength_correct.
    reflexivity.
Qed.
