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
From SimpleC.EE.CAV.proof_20260625_00160829605_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Local Open Scope sac.

Lemma proof_of_p096_count_up_to_safety_wit_12 : p096_count_up_to_safety_wit_12.
Proof.
  pre_process.
  match goal with
  | H : count_up_to_state _ _ |- _ =>
      unfold count_up_to_state in H;
      destruct H as (_ & _ & Hprimes & _ & _ & _)
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - assert (Hin : In (Znth j output_l 0) output_l).
    {
      unfold Znth.
      apply nth_In.
      assert (Hnat : (Z.to_nat j < length output_l)%nat).
      {
        assert (Hlen : output_size = Z.of_nat (length output_l)).
        { rewrite H5. apply Zlength_correct. }
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Hlen.
        lia.
      }
      lia.
    }
    specialize (Hprimes _ Hin).
    destruct Hprimes as [[Hge _] _].
    enough (Znth j output_l 0 <> 0) by auto.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_13 : p096_count_up_to_safety_wit_13.
Proof.
  pre_process.
  match goal with
  | H : count_up_to_state _ _ |- _ =>
      unfold count_up_to_state in H;
      destruct H as (_ & _ & Hprimes & _ & _ & _)
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - assert (Hin : In (Znth j output_l 0) output_l).
    {
      unfold Znth.
      apply nth_In.
      assert (Hnat : (Z.to_nat j < length output_l)%nat).
      {
        assert (Hlen : output_size = Z.of_nat (length output_l)).
        { rewrite H5. apply Zlength_correct. }
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Hlen.
        lia.
      }
      lia.
    }
    specialize (Hprimes _ Hin).
    destruct Hprimes as [[Hge _] _].
    enough (Znth j output_l 0 <> 0) by auto.
    lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  left.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - unfold count_up_to_state.
    split_pures; try lia.
    + intros p Hin. inversion Hin.
    + intros p Hp. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2_1 : p096_count_up_to_entail_wit_2_1.
Proof.
  pre_process.
  apply Zlength_nil_inv in H7.
  subst output_l_2.
  Exists nil.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size nil).
    cancel (IntArray.undef_seg data output_size n_pre).
  - split_pures; try lia.
    + reflexivity.
    + unfold count_up_to_state in H10.
      exact H10.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2_2 : p096_count_up_to_entail_wit_2_2.
Proof.
  pre_process.
  apply Zlength_nil_inv in H7.
  subst output_l_2.
  Exists nil.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size nil).
    cancel (IntArray.undef_seg data output_size n_pre).
  - split_pures; try lia.
    + reflexivity.
    + unfold count_up_to_state in H10.
      exact H10.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3 : p096_count_up_to_entail_wit_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size n_pre).
  - split_pures; try lia.
    + unfold prime_test_state.
      split; [lia | split; [lia | split]].
      * intros _ k Hk. lia.
      * intros Hc. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4 : p096_count_up_to_entail_wit_4.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data output_size n_pre).
  - split_pures; try lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_5_1 : p096_count_up_to_entail_wit_5_1.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data output_size n_pre).
  - unfold prime_test_state in H16.
    destruct H16 as (Hrange & Hisp & Hkeep & Hfound).
    split_pures; try lia.
    + split; [lia | split; [lia | split]].
      * intros Hnz k Hk. lia.
      * intros _. exists j. repeat split; try lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_5_2 : p096_count_up_to_entail_wit_5_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data output_size n_pre).
  - unfold prime_test_state in H16.
    destruct H16 as (Hrange & Hisp & Hkeep & Hfound).
    split_pures; try lia.
    + split; [lia | split; [lia | split]].
      * intros Hnz k Hk Hbound.
        assert (k < j \/ k = j) by lia.
        destruct H16 as [Hlt | ->].
        -- eapply Hkeep; eauto.
        -- exact H.
      * intros Hz.
        destruct (Hfound Hz) as [k [Hk1 [Hk2 Hk3]]].
        exists k. repeat split; try lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_6_1 : p096_count_up_to_entail_wit_6_1.
Proof.
  pre_process.
  apply Zlength_nil_inv in H5.
  subst output_l_2.
  right.
  Exists (i :: nil).
  split_pure_spatial.
  - change (IntArray.seg data 0 (output_size + 1) (nil ++ i :: nil))
      with (IntArray.seg data 0 (output_size + 1) (i :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (i :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) n_pre).
  - assert (Hi2 : i = 2).
    {
      unfold count_up_to_state in H6.
      destruct H6 as (_ & _ & _ & Hall & _ & _).
      destruct (Z_lt_ge_dec 2 i) as [Hlt | Hge]; [| lia].
      specialize (Hall 2 ltac:(lia) prime_2).
      inversion Hall.
    }
    subst i.
    split_pures; try lia.
    + unfold count_up_to_state.
      repeat split; simpl; try lia.
      * intros p [Hp | []]. subst p. split; [lia | split; [lia | exact prime_2]].
      * intros p Hp Hprime.
        assert (p = 2) by lia.
        subst p. simpl. auto.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_6_2 : p096_count_up_to_entail_wit_6_2.
Proof.
  pre_process.
  right.
  Exists (output_l_2 ++ i :: nil).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) n_pre).
  - split_pures; try lia.
    + rewrite Zlength_app. simpl. lia.
    + unfold count_up_to_state in H15.
      destruct H15 as (Hi_lo & Hlen & Hsound & Hcomplete & Hsorted & Hnodup).
      unfold prime_test_state in H16.
      destruct H16 as (_ & _ & Hkeep & _).
      repeat split; try lia.
      * intros p Hin.
        apply in_app_or in Hin as [Hin | [Hp | []]].
        -- specialize (Hsound _ Hin). lia.
        -- subst p.
           assert (Hpf :
             forall n : Z, 1 < n < i -> ~ (n | i)).
           {
             intros n Hn Hdiv.
             assert (Hprime_factor : forall m : Z, 1 < m -> exists q : Z, prime q /\ (q | m)).
             {
               refine (well_founded_induction_type Wf_Z.R_wf _).
               intros m IHm Hm.
               destruct (prime_dec m) as [Hmprime | Hmprime].
               - exists m; auto.
               - destruct (not_prime_divide m Hm Hmprime) as [d [[Hd1 Hd2] Hddiv]].
                 destruct (IHm d ltac:(lia) Hd1) as [q [Hqprime Hqdiv]].
                 exists q. split; [exact Hqprime | eapply Z.divide_trans; eauto].
             }
             destruct (Hprime_factor n Hn.(proj1)) as [q [Hqprime Hqdiv]].
             assert (2 <= q < i) by (split; [apply prime_ge_2; exact Hqprime | eapply Z.lt_le_trans; [apply Z.divide_pos_le; try apply prime_ge_2; lia | lia]]).
             specialize (Hcomplete q H0 Hqprime).
             assert (Hidx : exists k, 0 <= k < Zlength output_l_2 /\ Znth k output_l_2 0 = q).
             {
               apply In_nth with (d := 0) in Hcomplete as [n0 [Hn0 Hnth]].
               exists (Z.of_nat n0). split.
               - rewrite Zlength_correct. lia.
               - unfold Znth. rewrite Nat2Z.id. exact Hnth.
             }
             destruct Hidx as [k [Hk Hkq]].
             assert (k < j).
             {
               assert (Hss : StronglySorted Z.lt output_l_2).
               { apply Sorted_StronglySorted; [intros ?? ??. lia | exact Hsorted]. }
               assert (Hmon : forall a b, 0 <= a < b < Zlength output_l_2 -> Znth a output_l_2 0 < Znth b output_l_2 0).
               {
                 clear Hcomplete Hkeep Hdiv Hn Hqdiv Hqprime.
                 intros a b Hab.
                 revert a b Hab Hss.
                 induction output_l_2 as [|x xs IH]; intros a b Hab Hss; simpl in *.
                 - lia.
                 - inversion Hss as [|? ? Hforall Htail]; subst.
                   destruct (Z.eq_dec a 0) as [-> | Ha].
                   + assert (0 < b) by lia.
                     destruct b; try lia.
                     simpl.
                     assert (In (Znth (Z.of_nat b) xs 0) xs).
                     { apply Znth_In. rewrite Zlength_correct in Hab. lia. }
                     apply Forall_forall with (x := Znth (Z.of_nat b) xs 0) in Hforall; auto.
                   + assert (0 <= a - 1 < b - 1 < Zlength xs) by (rewrite Zlength_correct in Hab; lia).
                     apply IH; auto.
               }
               destruct (Z_lt_ge_dec j k).
               -- exfalso.
                  assert (Znth j output_l_2 0 < Znth k output_l_2 0) by (apply Hmon; rewrite H7; lia).
                  rewrite Hkq in H1. lia.
               -- lia.
             }
             specialize (Hkeep H13 k ltac:(lia)).
             rewrite Hkq in Hkeep.
             apply Hkeep.
             split.
             -- exact H14.
             -- assert (q <= n / q).
                {
                  destruct Hqdiv as [t Ht].
                  subst n.
                  rewrite Z.mul_comm.
                  rewrite Z.div_mul by lia.
                  assert (q <= t).
                  { apply Z.divide_pos_le with (b := i); try lia.
                    - apply prime_ge_2; exact Hqprime.
                    - eapply Z.divide_trans; eauto.
                  }
                  lia.
                }
                eapply Z.le_trans; eauto.
           }
           assert (Hprimei : prime i).
           {
             apply prime_alt. split; [lia | exact Hpf].
           }
           split; [lia | split; [lia | exact Hprimei]].
      * intros p Hp Hprime.
        destruct (Z_lt_ge_dec p i) as [Hlt | Heq].
        -- apply in_or_app. left. eapply Hcomplete; eauto.
        -- assert (p = i) by lia. subst p.
           apply in_or_app. right. simpl. auto.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_6_3 : p096_count_up_to_entail_wit_6_3.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_6_4 : p096_count_up_to_entail_wit_6_4.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_entail_wit_6_5 : p096_count_up_to_entail_wit_6_5.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_return_wit_2 : p096_count_up_to_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p096_count_up_to_return_wit_3 : p096_count_up_to_return_wit_3.
Proof. Admitted. 
