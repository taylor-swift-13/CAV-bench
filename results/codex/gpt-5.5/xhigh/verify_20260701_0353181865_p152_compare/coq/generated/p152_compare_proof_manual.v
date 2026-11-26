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
From SimpleC.EE.CAV.verify_20260701_0353181865_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold compare_int_range in H12.
    specialize (H12 i).
    lia.
  - dump_pre_spatial.
    unfold compare_int_range in H12.
    specialize (H12 i).
    lia.
Qed. 

Lemma proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p152_compare_entail_wit_3 : p152_compare_entail_wit_3.
Proof.
  pre_process.
  Exists (@nil Z).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data n).
    cancel (IntArray.undef_seg data 0 n).
    rewrite IntArray.seg_empty.
    split_pure_spatial.
    + cancel emp.
    + split_pures.
      dump_pre_spatial.
      lia.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_nil.
      lia.
    + unfold compare_prefix, compare_prefix_list.
      repeat split; try lia.
Qed. 

Lemma proof_of_p152_compare_entail_wit_4 : p152_compare_entail_wit_4.
Proof.
  pre_process.
  Exists output_prefix_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.seg data 0 i output_prefix_2).
    cancel (IntArray.undef_seg data i n).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold compare_int_range in H12.
      specialize (H12 i).
      lia.
    + unfold compare_int_range in H12.
      specialize (H12 i).
      lia.
Qed. 

Lemma proof_of_p152_compare_entail_wit_5 : p152_compare_entail_wit_5.
Proof.
  pre_process.
  Exists output_prefix_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.seg data 0 i output_prefix_2).
    cancel (IntArray.undef_seg data i n).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 

Lemma proof_of_p152_compare_entail_wit_6 : p152_compare_entail_wit_6.
Proof.
  pre_process.
  Exists (output_prefix_2 ++ value :: nil).
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    cancel (IntArray.seg data 0 (i + 1) (output_prefix_2 ++ value :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      lia.
    + unfold compare_prefix in H14 |- *.
      destruct H14 as [[Hcp_nonneg Hcp_game] [Hcp_guess Hcp_eq]].
      repeat split; try lia.
      unfold compare_prefix_list in Hcp_eq |- *.
      assert (Hcompare_list_snoc:
        forall (l1 l2 : list Z) (g q : Z),
          Zlength l1 = Zlength l2 ->
          compare_list (l1 ++ g :: nil) (l2 ++ q :: nil) =
          compare_list l1 l2 ++ Z.abs (g - q) :: nil).
      {
        induction l1 as [|a l1 IH]; intros l2 g q Hlen.
        - destruct l2 as [|b l2]; simpl in *.
          + reflexivity.
          + rewrite Zlength_nil in Hlen.
            rewrite Zlength_cons in Hlen.
            pose proof (Zlength_nonneg l2).
            lia.
        - destruct l2 as [|b l2]; simpl in *.
          + rewrite Zlength_cons in Hlen.
            rewrite Zlength_nil in Hlen.
            pose proof (Zlength_nonneg l1).
            lia.
          + f_equal.
            apply IH.
            rewrite !Zlength_cons in Hlen.
            lia.
      }
      assert (Hsub_game:
        sublist 0 (i + 1) game_l =
        sublist 0 i game_l ++ Znth i game_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i game_l) by lia.
        rewrite (sublist_single 0 i game_l) by lia.
        reflexivity.
      }
      assert (Hsub_guess:
        sublist 0 (i + 1) guess_l =
        sublist 0 i guess_l ++ Znth i guess_l 0 :: nil).
      {
        rewrite (sublist_split 0 (i + 1) i guess_l) by lia.
        rewrite (sublist_single 0 i guess_l) by lia.
        reflexivity.
      }
      assert (Hsub_len:
        Zlength (sublist 0 i game_l) = Zlength (sublist 0 i guess_l)).
      {
        rewrite !Zlength_sublist; lia.
      }
      rewrite Hsub_game, Hsub_guess.
      rewrite Hcompare_list_snoc by exact Hsub_len.
      rewrite Hcp_eq.
      rewrite H11.
      reflexivity.
Qed. 

Lemma proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.
Proof.
  pre_process.
  assert (Hi: i = n) by lia.
  Exists output_prefix n data_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n).
    cancel (IntArray.full game_pre game_size_pre game_l).
    cancel (IntArray.full guess_pre guess_size_pre guess_l).
    rewrite Hi.
    rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full data_2 0 n output_prefix).
    replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
    replace (n - 0) with n by lia.
    cancel (IntArray.full data_2 n output_prefix).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + unfold problem_152_spec.
      repeat split; try lia.
      * intros k Hk.
        assert (Hcompare_list_Znth:
          forall (game guess : list Z) (k : Z),
            Zlength game = Zlength guess ->
            0 <= k < Zlength game ->
            Znth k (compare_list game guess) 0 =
            Z.abs (Znth k game 0 - Znth k guess 0)).
        {
          induction game as [|g gs IH]; intros guess k0 Hlen Hrange.
          - rewrite Zlength_nil in Hrange.
            lia.
          - destruct guess as [|q qs].
            + rewrite Zlength_cons in Hlen.
              rewrite Zlength_nil in Hlen.
              pose proof (Zlength_nonneg gs).
              lia.
            + destruct (Z.eq_dec k0 0) as [Hk0 | Hk0].
              -- subst k0.
                 simpl.
                 rewrite !Znth0_cons.
                 reflexivity.
              -- simpl.
                 rewrite !Znth_cons by lia.
                 apply IH.
                 ++ rewrite !Zlength_cons in Hlen.
                    lia.
                 ++ rewrite Zlength_cons in Hrange.
                    lia.
        }
        unfold compare_prefix in H13.
        destruct H13 as [[Hcp_nonneg Hcp_game] [Hcp_guess Hcp_eq]].
        unfold compare_prefix_list in Hcp_eq.
        rewrite Hi in Hcp_eq.
        rewrite (sublist_self game_l n) in Hcp_eq by lia.
        rewrite (sublist_self guess_l n) in Hcp_eq by lia.
        rewrite Hcp_eq.
        apply Hcompare_list_Znth.
        -- unfold problem_152_pre in H11.
           exact H11.
        -- lia.
Qed. 
