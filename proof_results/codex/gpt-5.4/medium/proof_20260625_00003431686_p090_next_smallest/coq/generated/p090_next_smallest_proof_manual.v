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
From SimpleC.EE.CAV.proof_20260625_00003431686_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_to_seg lst_pre lst_size_pre input_l).
  rewrite (IntArray.undef_seg_empty lst_pre lst_size_pre).
  split_pure_spatial.
  - cancel (IntArray.seg lst_pre 0 lst_size_pre input_l).
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process.
  assert (Hlen_sorted_full : Zlength sorted_full_l = lst_size_pre) by exact (eq_sym H0).
  assert (Hsorted_full_eq : sorted_full_l = sorted_l_2).
  {
    rewrite <- (sublist_self sorted_full_l lst_size_pre) at 1 by exact H0.
    rewrite H1.
    reflexivity.
  }
  Exists sorted_l_2.
  split_pure_spatial.
  - subst sorted_full_l.
    cancel (IntArray.full lst_pre lst_size_pre sorted_l_2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial. first [assumption | lia].
    + dump_pre_spatial.
      unfold next_smallest_sorted_bridge.
      split.
      * intros i Hi Hnodiff_prefix Hneq.
        destruct Hi as [Hi_lo Hi_hi].
        unfold sorted_int_list_by in H3.
        simpl in H3.
        assert (Hlen : Zlength sorted_l_2 = lst_size_pre) by exact (eq_sym H).
        assert (Hnonempty : 0 < Zlength sorted_l_2) by lia.
        assert (Hs1_in_sorted : In (Znth 0 sorted_l_2 0) sorted_l_2).
        {
          destruct sorted_l_2 as [|a tl].
          - rewrite Zlength_nil in Hnonempty. lia.
          - simpl. rewrite Znth0_cons. auto.
        }
        assert (Hz_in_sorted : In (Znth i sorted_l_2 0) sorted_l_2).
        {
          assert (Hj_range : 0 <= i < Zlength sorted_l_2) by lia.
          clear - Hj_range.
          revert i Hj_range.
          induction sorted_l_2 as [|a tl IH]; intros j Hj_range; simpl in *.
          - rewrite Zlength_nil in Hj_range. lia.
          - destruct (Z.eq_dec j 0) as [->|Hj0].
            + simpl. rewrite Znth0_cons. auto.
            + apply in_cons.
              rewrite (Znth_cons 0 j a tl) by lia.
              apply IH.
              rewrite Zlength_cons in Hj_range. lia.
        }
        assert (Hs1_in_input : In (Znth 0 sorted_l_2 0) input_l).
        {
          eapply Permutation_in.
          2: exact Hs1_in_sorted.
          symmetry; exact H3.
        }
        assert (Hz_in_input : In (Znth i sorted_l_2 0) input_l).
        {
          eapply Permutation_in.
          2: exact Hz_in_sorted.
          symmetry; exact H3.
        }
        assert (Hsorted_ss : Sorted.StronglySorted Z.le sorted_l_2).
        {
          apply Sorted.Sorted_StronglySorted.
          intros ? ? ?; lia.
          exact H2.
        }
        assert (Hprefix_const : forall k, 0 <= k < i -> Znth k sorted_l_2 0 = Znth 0 sorted_l_2 0).
        {
          intros k Hk.
          remember (Z.to_nat k) as n eqn:Hn.
          assert (Hk_nat : Z.of_nat n = k).
          { subst n. apply Z2Nat.id. lia. }
          clear Hn.
          revert k Hk Hk_nat.
          induction n as [|n IH]; intros j Hj Hj_nat.
          - destruct j as [|j'|j']; simpl in Hj_nat.
            + reflexivity.
            + lia.
            + lia.
          - assert (j > 0) by (rewrite <- Hj_nat; lia).
            assert (1 <= j < i) as Hj1 by lia.
            specialize (Hnodiff_prefix j Hj1).
            rewrite Hnodiff_prefix.
            apply IH with (k := j - 1); lia.
        }
        assert (Hstrict : Znth 0 sorted_l_2 0 < Znth i sorted_l_2 0).
        {
          assert (Hprev0 : Znth (i - 1) sorted_l_2 0 = Znth 0 sorted_l_2 0).
          { apply Hprefix_const; lia. }
          assert (Hle_prev_i : Znth (i - 1) sorted_l_2 0 <= Znth i sorted_l_2 0).
          {
            assert (Hj_range : 1 <= i < Zlength sorted_l_2) by lia.
            clear - H2 Hj_range.
            unfold sorted_int_list_by in H2; simpl in H2.
            revert i Hj_range H2.
            induction sorted_l_2 as [|a tl IH]; intros j Hj_range Hsorted; simpl in *.
            - rewrite Zlength_nil in Hj_range. lia.
            - destruct (Z.eq_dec j 1).
              + subst j.
                pose proof (Sorted.Sorted_inv Hsorted) as [_ Hhd].
                destruct tl as [|b tl'].
                * exfalso. rewrite Zlength_cons, Zlength_nil in Hj_range. lia.
                * apply Sorted.HdRel_inv in Hhd.
                  exact Hhd.
              + assert (j > 1) by lia.
                pose proof (Sorted.Sorted_inv Hsorted) as [Htl _].
                rewrite (Znth_cons 0 (j - 1) a tl) by lia.
                rewrite (Znth_cons 0 j a tl) by lia.
                apply IH.
                * rewrite Zlength_cons in Hj_range. lia.
                * exact Htl.
          }
          lia.
        }
        right.
        exists (Znth 0 sorted_l_2 0).
        repeat split.
        -- exact Hs1_in_input.
        -- intros x Hx.
           assert (Hx_sorted : In x sorted_l_2).
           {
             eapply Permutation_in.
             2: exact Hx.
             exact H3.
           }
           clear - Hsorted_ss Hx_sorted.
           induction Hsorted_ss as [|a l Hss IH Hforall]; simpl in *.
           ++ contradiction.
           ++ destruct Hx_sorted as [->|Hx_sorted].
              ** rewrite Znth0_cons. lia.
              ** apply Forall_forall with (x := x) in Hforall; auto.
        -- exact Hz_in_input.
        -- exact Hstrict.
        -- intros y Hy Hygt.
           assert (Hy_sorted : In y sorted_l_2).
           {
             eapply Permutation_in.
             2: exact Hy.
             exact H3.
           }
           assert (Hyzero : y <> Znth 0 sorted_l_2 0) by lia.
           assert (Hex_idx : exists k, 0 <= k < Zlength sorted_l_2 /\ Znth k sorted_l_2 0 = y).
           {
             clear - Hy_sorted.
             induction sorted_l_2 as [|a tl IH]; simpl in *.
             - contradiction.
             - destruct Hy_sorted as [->|Hin].
               + exists 0.
                 split.
                 * rewrite Zlength_cons. pose proof (Zlength_nonneg tl). lia.
                 * rewrite Znth0_cons. reflexivity.
               + destruct IH as [k [Hk Hz]]; auto.
                 exists (k + 1). rewrite Zlength_cons. split; [lia|].
                 rewrite (Znth_cons 0 (k + 1) a tl) by lia.
                 replace (k + 1 - 1) with k by lia.
                 exact Hz.
           }
           destruct Hex_idx as [k [Hk_range Hk_eq]].
           assert (Hk_ge_i : i <= k).
           {
             destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
             - exfalso.
               rewrite <- Hk_eq in Hygt.
               rewrite (Hprefix_const k) in Hygt by lia.
               lia.
             - lia.
           }
           clear - H3 Hlen Hi_hi Hk_range Hk_eq Hk_ge_i.
           revert i k Hi_hi Hk_range Hk_eq Hk_ge_i H3 Hlen.
           induction sorted_l_2 as [|a tl IH]; intros j k Hjhi Hkr Hkeq Hjk Hsorted Hlen'; simpl in *.
           ++ rewrite Zlength_nil in Hlen'. lia.
           ++ destruct (Z.eq_dec j 0); lia.
      * intros Hnod_size.
        left.
        split.
        -- reflexivity.
        -- intro Htwo.
           destruct Htwo as [x [y [Hx [Hy Hneqxy]]]].
           assert (Hall_eq : forall v, In v sorted_l_2 -> v = Znth 0 sorted_l_2 0).
           {
             intros v Hv.
             assert (Hex_idx : exists k, 0 <= k < Zlength sorted_l_2 /\ Znth k sorted_l_2 0 = v).
             {
               clear - Hv.
               induction sorted_l_2 as [|a tl IH]; simpl in *.
               - contradiction.
               - destruct Hv as [->|Hv].
                 + exists 0. rewrite Zlength_cons. split; [lia|rewrite Znth0_cons; reflexivity].
                 + destruct IH as [k [Hk Hz]]; auto.
                   exists (k + 1). rewrite Zlength_cons. split; [lia|].
                   rewrite (Znth_cons 0 (k + 1) a tl) by lia.
                   replace (k + 1 - 1) with k by lia.
                   exact Hz.
             }
             destruct Hex_idx as [k [Hk_range Hk_eq]].
             destruct (Z.eq_dec k 0) as [->|Hk0].
             - rewrite Znth0_cons in Hk_eq. exact Hk_eq.
             - assert (1 <= k < lst_size_pre) by lia.
               specialize (Hnod_size k H).
               assert (Hprev : Znth (k - 1) sorted_l_2 0 = Znth 0 sorted_l_2 0).
               {
                 clear - Hnod_size Hk_range Hk0.
                 induction k using Z.peano_ind.
                 + lia.
                 + lia.
                 + specialize (Hnod_size x ltac:(lia)).
                   rewrite Hnod_size.
                   apply IHk; lia.
               }
               lia.
           }
           assert (Hx_sorted : In x sorted_l_2).
           {
             eapply Permutation_in.
             2: exact Hx.
             exact H4.
           }
           assert (Hy_sorted : In y sorted_l_2).
           {
             eapply Permutation_in.
             2: exact Hy.
             exact H4.
           }
           rewrite (Hall_eq x Hx_sorted) in Hneqxy.
           rewrite (Hall_eq y Hy_sorted) in Hneqxy.
           contradiction.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold no_distinct_prefix.
      intros k Hk.
      lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l_2).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold no_distinct_prefix.
      intros k Hk.
      destruct (Z.eq_dec k i) as [->|Hneqk].
      * exact H.
      * apply H10. lia.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l).
  - split_pures.
    + dump_pre_spatial.
      assert (Hi_eq : i = lst_size_pre) by lia.
      subst i.
      destruct H8 as [_ Hnone].
      apply Hnone.
      exact H11.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre sorted_l).
  - split_pures.
    + dump_pre_spatial.
      destruct H8 as [Hsome _].
      eapply Hsome; eauto.
      split; lia.
    + dump_pre_spatial. exact H4.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  pre_process.
  Exists input_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      left.
      split; [reflexivity|].
      intro Hdistinct.
      destruct Hdistinct as [x [y [Hx [Hy Hxy]]]].
      assert (Hxlen : Zlength input_l >= 1).
      {
        clear - Hx.
        induction input_l as [|a tl IH]; simpl in *.
        - contradiction.
        - rewrite Zlength_cons. lia.
      }
      assert (Hylen : Zlength input_l >= 1).
      {
        clear - Hy.
        induction input_l as [|a tl IH]; simpl in *.
        - contradiction.
        - rewrite Zlength_cons. lia.
      }
      lia.
    + dump_pre_spatial. exact H4.
Qed.
