Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
Require Import Coq.ZArith.Znumtheory.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260627_03080221561_p096_count_up_to Require Import p096_count_up_to_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p096_count_up_to.
Local Open Scope sac.

Lemma proof_of_p096_count_up_to_safety_wit_10 : p096_count_up_to_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. left; lia.
  - dump_pre_spatial.
    assert (2 <= Znth (j - 0) output_l 0 < i).
    { replace (j - 0) with j by lia. apply H15; lia. }
    lia.
Qed.

Lemma proof_of_p096_count_up_to_safety_wit_11 : p096_count_up_to_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. left; lia.
  - dump_pre_spatial.
    assert (2 <= Znth (j - 0) output_l 0 < i).
    { replace (j - 0) with j by lia. apply H16; lia. }
    lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_1 : p096_count_up_to_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 n_pre).
  2: { lia. }
  rewrite (IntArray.undef_seg_empty retval_2 0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n_pre).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
  - split_pures.
    all: dump_pre_spatial; try (rewrite Zlength_nil; lia); try lia.
    + unfold count_up_to_state; simpl.
      split; [lia|].
      split; [rewrite Zlength_nil; lia|].
      split; [intros p Hp; inversion Hp|].
      split; [intros p Hp _; lia|].
      split; constructor.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_2 : p096_count_up_to_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    + exact H10.
    + unfold prime_test_state.
      repeat split; try lia; intros; lia.
    + exact H11.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_1 : p096_count_up_to_entail_wit_3_1.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    + exact H15.
    + unfold prime_test_state.
      repeat split; try lia.
      intros _.
      exists j.
      replace (j - 0) with j in * by lia.
      repeat split; try lia.
      * rewrite <- (Z.quot_div_nonneg i (Znth j output_l_2 0)).
        -- exact H0.
        -- lia.
        -- pose proof (H17 j ltac:(lia)) as Hj_range. lia.
      * rewrite <- (Z.rem_mod_nonneg i (Znth j output_l_2 0)).
        -- exact H.
        -- lia.
        -- pose proof (H17 j ltac:(lia)) as Hj_range. lia.
    + exact H17.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_3_2 : p096_count_up_to_entail_wit_3_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    + exact H15.
    + unfold prime_test_state in *.
      destruct H16 as [Hj_range [Hisp_range [Hnot_div Hhas_div]]].
      repeat split; try lia.
      * intros Hispnz k Hk Hle.
        replace (j - 0) with j in H by lia.
        destruct (Z_lt_ge_dec k j).
        -- apply Hnot_div; try lia; exact Hle.
        -- assert (k = j) by lia.
           subst k.
           rewrite (Z.rem_mod_nonneg i (Znth j output_l_2 0)) in H.
           ++ exact H.
           ++ lia.
           ++ pose proof (H17 j ltac:(lia)) as Hj_value_range. lia.
      * intros Hispeq.
        destruct (Hhas_div Hispeq) as [k [Hk_range [Hk_le Hk_mod]]].
        exists k. repeat split; try lia; assumption.
    + exact H17.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_1 : p096_count_up_to_entail_wit_4_1.
Proof.
  pre_process.
  assert (prime_factor:
    forall m : Z,
      0 <= m ->
      2 <= m ->
      exists p : Z, 2 <= p <= m /\ prime p /\ (p | m)).
  {
    intros m Hm_nonneg.
    pattern m.
    apply Z_lt_induction.
    intros x IH Hx_ge2.
    destruct (prime_dec x) as [Hx_prime | Hx_not_prime].
    - exists x. split; [lia|]. split; [exact Hx_prime| apply Z.divide_refl].
    - destruct (not_prime_divide x ltac:(lia) Hx_not_prime)
        as [d [[Hd_low Hd_high] Hd_div]].
      destruct (IH d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      exists p. split; [lia|]. split; [exact Hp_prime|].
      eapply Z.divide_trans; [exact Hp_div_d| exact Hd_div].
    - exact Hm_nonneg.
  }
  assert (Hnil: output_l_2 = nil).
  { apply Zlength_nil_inv. lia. }
  unfold count_up_to_state in H10.
  destruct H10 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
  assert (Hi_prime: prime i).
  {
    destruct (prime_dec i) as [Hi_prime | Hi_not_prime].
    - exact Hi_prime.
    - destruct (not_prime_divide i ltac:(lia) Hi_not_prime)
        as [d [[Hd_low Hd_high] Hd_div]].
      destruct (prime_factor d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      specialize (Hcomplete p ltac:(lia) Hp_prime).
      rewrite Hnil in Hcomplete. inversion Hcomplete.
  }
  Exists (output_l_2 ++ i :: nil).
  split_pure_spatial.
  - cancel (IntArray.undef_seg data (output_size + 1) n_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try rewrite Zlength_app_cons; try lia.
    + unfold count_up_to_state.
      split; [lia|].
      split; [rewrite Zlength_app_cons; lia|].
      split.
      * intros p Hp_in.
        apply in_app_or in Hp_in.
        destruct Hp_in as [Hp_old | Hp_single].
        -- rewrite Hnil in Hp_old. inversion Hp_old.
        -- simpl in Hp_single. destruct Hp_single as [Hp_eq | Hp_nil].
           ++ subst p. split; [lia| exact Hi_prime].
           ++ contradiction.
      * split.
        -- intros p Hp_range Hp_prime.
           destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
           ++ specialize (Hcomplete p ltac:(lia) Hp_prime).
              rewrite Hnil in Hcomplete. inversion Hcomplete.
           ++ assert (p = i) by lia. subst p.
              apply in_or_app. right. simpl. auto.
        -- split.
           ++ rewrite Hnil. simpl. constructor; constructor.
           ++ rewrite Hnil. simpl. constructor; [intro Hfalse; inversion Hfalse| constructor].
    + intros k Hk.
      rewrite Hnil. rewrite app_nil_l.
      replace k with 0 by lia.
      rewrite Znth0_cons. lia.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_4_2 : p096_count_up_to_entail_wit_4_2.
Proof.
  pre_process.
  assert (prime_factor:
    forall m : Z,
      0 <= m ->
      2 <= m ->
      exists p : Z, 2 <= p <= m /\ prime p /\ (p | m)).
  {
    intros m Hm_nonneg.
    pattern m.
    apply Z_lt_induction.
    intros x IH Hx_ge2.
    destruct (prime_dec x) as [Hx_prime | Hx_not_prime].
    - exists x. split; [lia|]. split; [exact Hx_prime| apply Z.divide_refl].
    - destruct (not_prime_divide x ltac:(lia) Hx_not_prime)
        as [d [[Hd_low Hd_high] Hd_div]].
      destruct (IH d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      exists p. split; [lia|]. split; [exact Hp_prime|].
      eapply Z.divide_trans; [exact Hp_div_d| exact Hd_div].
    - exact Hm_nonneg.
  }
  assert (small_prime_factor:
    forall m : Z,
      2 <= m ->
      ~ prime m ->
      exists p : Z, 2 <= p < m /\ prime p /\ (p | m) /\ p <= m / p).
  {
    intros m Hm_ge2 Hm_not_prime.
    destruct (not_prime_divide m ltac:(lia) Hm_not_prime)
      as [d [[Hd_low Hd_high] Hd_div_m]].
    pose proof (Zdivide_Zdiv_eq d m ltac:(lia) Hd_div_m) as Hm_eq.
    set (q := m / d) in *.
    assert (2 <= q < m) by nia.
    assert (Hq_div_m: (q | m)).
    { exists d. rewrite Hm_eq. subst q. ring. }
    destruct (Z_le_gt_dec d q) as [Hd_le_q | Hq_lt_d].
    - destruct (prime_factor d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      exists p. split; [lia|].
      split; [exact Hp_prime|].
      split.
      + eapply Z.divide_trans; [exact Hp_div_d| exact Hd_div_m].
      + apply Z.div_le_lower_bound; nia.
    - destruct (prime_factor q ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_q] [Hp_prime Hp_div_q]]].
      exists p. split; [lia|].
      split; [exact Hp_prime|].
      split.
      + eapply Z.divide_trans; [exact Hp_div_q| exact Hq_div_m].
      + apply Z.div_le_lower_bound; nia.
  }
  assert (In_Znth_Zlength_local:
    forall (A : Type) (xs : list A) (x dflt : A),
      In x xs ->
      exists p, 0 <= p < Zlength xs /\ Znth p xs dflt = x).
  {
    intros A xs x dflt Hin.
    apply In_nth with (d := dflt) in Hin as [n [Hn Hnth]].
    exists (Z.of_nat n).
    split.
    - rewrite Zlength_correct. lia.
    - unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Sorted_Znth_lt:
    forall l a b,
      Sorted Z.lt l ->
      0 <= a < b ->
      b < Zlength l ->
      Znth a l 0 < Znth b l 0).
  {
    intros l a b Hsorted Hab Hb.
    pose proof (Sorted_StronglySorted (A:=Z) (R:=Z.lt) ltac:(intros ???; lia) Hsorted)
      as Hstrong.
    revert a b Hab Hb.
    induction Hstrong as [|x xs Hstrong IH Hforall]; intros a b Hab Hb.
    - rewrite Zlength_nil in Hb. lia.
    - destruct (Z.eq_dec a 0) as [Ha0 | Ha0].
      + subst a.
        rewrite Znth0_cons.
        assert (0 < b) by lia.
        rewrite Znth_cons by lia.
        assert (Hin_tail: In (Znth (b - 1) xs 0) xs).
        {
          unfold Znth.
          apply nth_In.
          rewrite Zlength_cons in Hb.
          rewrite Zlength_correct in Hb.
          lia.
        }
        rewrite Forall_forall in Hforall.
        apply Hforall in Hin_tail.
        exact Hin_tail.
      + assert (a > 0) by lia.
        rewrite Znth_cons by lia.
        rewrite Znth_cons by lia.
        assert (Hsorted_xs: Sorted Z.lt xs).
        { apply StronglySorted_Sorted. exact Hstrong. }
        apply (IH Hsorted_xs (a - 1) (b - 1)); [lia|].
        rewrite Zlength_cons in Hb. lia.
  }
  assert (Sorted_snoc:
    forall l x,
      Sorted Z.lt l ->
      (forall p, In p l -> p < x) ->
      Sorted Z.lt (l ++ x :: nil)).
  {
    intros l x Hsorted Hall.
    apply StronglySorted_Sorted.
    pose proof (Sorted_StronglySorted (A:=Z) (R:=Z.lt) ltac:(intros ???; lia) Hsorted)
      as Hstrong.
    revert Hall.
    induction Hstrong as [|a l' Hstrong IH Hforall]; intros Hall.
    - simpl. constructor; [constructor| constructor].
    - simpl. constructor.
      + apply IH.
        * apply StronglySorted_Sorted. exact Hstrong.
        * intros p Hp. apply Hall. simpl. right. exact Hp.
      + apply Forall_app. split.
        * exact Hforall.
        * constructor; [apply Hall; simpl; auto| constructor].
  }
  replace (j - 0) with j in H by lia.
  assert (Hcut: Znth j output_l_2 0 > i / Znth j output_l_2 0).
  {
    rewrite (Z.quot_div_nonneg i (Znth j output_l_2 0)) in H.
    - exact H.
    - lia.
    - pose proof (H16 j ltac:(lia)) as Hj_value_range. lia.
  }
  unfold count_up_to_state in H14.
  destruct H14 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
  unfold prime_test_state in H15.
  destruct H15 as [Hj_state [Hisp_state [Hnot_div Hhas_div]]].
  assert (Hi_prime: prime i).
  {
    destruct (prime_dec i) as [Hi_prime | Hi_not_prime].
    - exact Hi_prime.
    - destruct (small_prime_factor i ltac:(lia) Hi_not_prime)
        as [p [[Hp_low Hp_lt_i] [Hp_prime [Hp_div_i Hp_sqrt]]]].
      specialize (Hcomplete p ltac:(lia) Hp_prime) as Hp_in.
      destruct (In_Znth_Zlength_local Z output_l_2 p 0 Hp_in)
        as [idx [Hidx_range Hidx_eq]].
      assert (Hidx_lt_j: idx < j).
      {
        destruct (Z_lt_ge_dec idx j) as [Hidx_lt_j | Hidx_ge_j].
        - exact Hidx_lt_j.
        - assert (Hj_range: 0 <= j < Zlength output_l_2) by lia.
          assert (Hj_le_p: Znth j output_l_2 0 <= p).
          {
            rewrite <- Hidx_eq.
            destruct (Z.eq_dec j idx) as [Hj_eq_idx | Hj_neq_idx].
            - subst idx. lia.
            - assert (j < idx) by lia.
              pose proof (Sorted_Znth_lt output_l_2 j idx Hsorted ltac:(lia) ltac:(lia)).
              lia.
          }
          assert (Hdiv_mono: i / p <= i / Znth j output_l_2 0).
          {
            destruct (Z.eq_dec (Znth j output_l_2 0) p) as [Heq | Hneq].
            - rewrite Heq. lia.
            - pose proof (H16 j ltac:(lia)) as Hj_value_range.
              apply Zdiv_le_compat_l; lia.
          }
          lia.
      }
      pose proof (Hnot_div H17 idx ltac:(lia)) as Hnot_div_idx.
      assert (Hidx_le_sqrt: Znth idx output_l_2 0 <= i / Znth idx output_l_2 0).
      { rewrite Hidx_eq. exact Hp_sqrt. }
      specialize (Hnot_div_idx Hidx_le_sqrt).
      rewrite Hidx_eq in Hnot_div_idx.
      assert (Hmod_zero: i mod p = 0).
      { apply Zdivide_mod. exact Hp_div_i. }
      contradiction.
  }
  Exists (output_l_2 ++ i :: nil).
  split_pure_spatial.
  - cancel (IntArray.undef_seg data (output_size + 1) n_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try rewrite Zlength_app_cons; try lia.
    + unfold count_up_to_state.
      split; [lia|].
      split; [rewrite Zlength_app_cons; lia|].
      split.
      * intros p Hp_in.
        apply in_app_or in Hp_in.
        destruct Hp_in as [Hp_old | Hp_single].
        -- destruct (Hin p Hp_old) as [Hp_old_range Hp_old_prime].
           split; [lia| exact Hp_old_prime].
        -- simpl in Hp_single. destruct Hp_single as [Hp_eq | Hp_nil].
           ++ subst p. split; [lia| exact Hi_prime].
           ++ contradiction.
      * split.
        -- intros p Hp_range Hp_prime.
           destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
           ++ apply in_or_app. left. apply Hcomplete; try lia; exact Hp_prime.
           ++ assert (p = i) by lia. subst p.
              apply in_or_app. right. simpl. auto.
        -- split.
           ++ apply Sorted_snoc; [exact Hsorted|].
              intros p Hp_in. specialize (Hin p Hp_in). lia.
           ++ apply NoDup_app.
              ** exact Hnodup.
              ** constructor; [intro Hfalse; inversion Hfalse| constructor].
              ** intros p Hp_old Hp_last.
                 simpl in Hp_last. destruct Hp_last as [Hp_eq | Hp_nil].
                 --- subst p. specialize (Hin i Hp_old). lia.
                 --- contradiction.
    + intros k Hk.
      destruct (Z_lt_ge_dec k output_size) as [Hk_old | Hk_new].
      * rewrite app_Znth1 by lia.
        pose proof (H16 k ltac:(lia)) as Hk_range.
        lia.
      * assert (k = output_size) by lia.
        subst k.
        rewrite H9.
        rewrite app_Znth2 by lia.
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        lia.
Qed. 

Lemma proof_of_p096_count_up_to_entail_wit_4_3 : p096_count_up_to_entail_wit_4_3.
Proof.
  pre_process.
  assert (prime_factor:
    forall m : Z,
      0 <= m ->
      2 <= m ->
      exists p : Z, 2 <= p <= m /\ prime p /\ (p | m)).
  {
    intros m Hm_nonneg.
    pattern m.
    apply Z_lt_induction.
    intros x IH Hx_ge2.
    destruct (prime_dec x) as [Hx_prime | Hx_not_prime].
    - exists x. split; [lia|]. split; [exact Hx_prime| apply Z.divide_refl].
    - destruct (not_prime_divide x ltac:(lia) Hx_not_prime)
        as [d [[Hd_low Hd_high] Hd_div]].
      destruct (IH d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      exists p. split; [lia|]. split; [exact Hp_prime|].
      eapply Z.divide_trans; [exact Hp_div_d| exact Hd_div].
    - exact Hm_nonneg.
  }
  assert (small_prime_factor:
    forall m : Z,
      2 <= m ->
      ~ prime m ->
      exists p : Z, 2 <= p < m /\ prime p /\ (p | m) /\ p <= m / p).
  {
    intros m Hm_ge2 Hm_not_prime.
    destruct (not_prime_divide m ltac:(lia) Hm_not_prime)
      as [d [[Hd_low Hd_high] Hd_div_m]].
    pose proof (Zdivide_Zdiv_eq d m ltac:(lia) Hd_div_m) as Hm_eq.
    set (q := m / d) in *.
    assert (2 <= q < m) by nia.
    assert (Hq_div_m: (q | m)).
    { exists d. rewrite Hm_eq. subst q. ring. }
    destruct (Z_le_gt_dec d q) as [Hd_le_q | Hq_lt_d].
    - destruct (prime_factor d ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_d] [Hp_prime Hp_div_d]]].
      exists p. split; [lia|].
      split; [exact Hp_prime|].
      split.
      + eapply Z.divide_trans; [exact Hp_div_d| exact Hd_div_m].
      + apply Z.div_le_lower_bound; nia.
    - destruct (prime_factor q ltac:(lia) ltac:(lia))
        as [p [[Hp_low Hp_le_q] [Hp_prime Hp_div_q]]].
      exists p. split; [lia|].
      split; [exact Hp_prime|].
      split.
      + eapply Z.divide_trans; [exact Hp_div_q| exact Hq_div_m].
      + apply Z.div_le_lower_bound; nia.
  }
  assert (In_Znth_Zlength_local:
    forall (A : Type) (xs : list A) (x dflt : A),
      In x xs ->
      exists p, 0 <= p < Zlength xs /\ Znth p xs dflt = x).
  {
    intros A xs x dflt Hin.
    apply In_nth with (d := dflt) in Hin as [n [Hn Hnth]].
    exists (Z.of_nat n).
    split.
    - rewrite Zlength_correct. lia.
    - unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Sorted_snoc:
    forall l x,
      Sorted Z.lt l ->
      (forall p, In p l -> p < x) ->
      Sorted Z.lt (l ++ x :: nil)).
  {
    intros l x Hsorted Hall.
    apply StronglySorted_Sorted.
    pose proof (Sorted_StronglySorted (A:=Z) (R:=Z.lt) ltac:(intros ???; lia) Hsorted)
      as Hstrong.
    revert Hall.
    induction Hstrong as [|a l' Hstrong IH Hforall]; intros Hall.
    - simpl. constructor; [constructor| constructor].
    - simpl. constructor.
      + apply IH.
        * apply StronglySorted_Sorted. exact Hstrong.
        * intros p Hp. apply Hall. simpl. right. exact Hp.
      + apply Forall_app. split.
        * exact Hforall.
        * constructor; [apply Hall; simpl; auto| constructor].
  }
  assert (Hj_eq_output: j = output_size) by lia.
  unfold count_up_to_state in H13.
  destruct H13 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
  unfold prime_test_state in H14.
  destruct H14 as [Hj_state [Hisp_state [Hnot_div Hhas_div]]].
  assert (Hi_prime: prime i).
  {
    destruct (prime_dec i) as [Hi_prime | Hi_not_prime].
    - exact Hi_prime.
    - destruct (small_prime_factor i ltac:(lia) Hi_not_prime)
        as [p [[Hp_low Hp_lt_i] [Hp_prime [Hp_div_i Hp_sqrt]]]].
      specialize (Hcomplete p ltac:(lia) Hp_prime) as Hp_in.
      destruct (In_Znth_Zlength_local Z output_l_2 p 0 Hp_in)
        as [idx [Hidx_range Hidx_eq]].
      pose proof (Hnot_div H16 idx ltac:(lia)) as Hnot_div_idx.
      assert (Hidx_le_sqrt: Znth idx output_l_2 0 <= i / Znth idx output_l_2 0).
      { rewrite Hidx_eq. exact Hp_sqrt. }
      specialize (Hnot_div_idx Hidx_le_sqrt).
      rewrite Hidx_eq in Hnot_div_idx.
      assert (Hmod_zero: i mod p = 0).
      { apply Zdivide_mod. exact Hp_div_i. }
      contradiction.
  }
  Exists (output_l_2 ++ i :: nil).
  split_pure_spatial.
  - cancel (IntArray.undef_seg data (output_size + 1) n_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (output_l_2 ++ i :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try rewrite Zlength_app_cons; try lia.
    + unfold count_up_to_state.
      split; [lia|].
      split; [rewrite Zlength_app_cons; lia|].
      split.
      * intros p Hp_in.
        apply in_app_or in Hp_in.
        destruct Hp_in as [Hp_old | Hp_single].
        -- destruct (Hin p Hp_old) as [Hp_old_range Hp_old_prime].
           split; [lia| exact Hp_old_prime].
        -- simpl in Hp_single. destruct Hp_single as [Hp_eq | Hp_nil].
           ++ subst p. split; [lia| exact Hi_prime].
           ++ contradiction.
      * split.
        -- intros p Hp_range Hp_prime.
           destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
           ++ apply in_or_app. left. apply Hcomplete; try lia; exact Hp_prime.
           ++ assert (p = i) by lia. subst p.
              apply in_or_app. right. simpl. auto.
        -- split.
           ++ apply Sorted_snoc; [exact Hsorted|].
              intros p Hp_in. specialize (Hin p Hp_in). lia.
           ++ apply NoDup_app.
              ** exact Hnodup.
              ** constructor; [intro Hfalse; inversion Hfalse| constructor].
              ** intros p Hp_old Hp_last.
                 simpl in Hp_last. destruct Hp_last as [Hp_eq | Hp_nil].
                 --- subst p. specialize (Hin i Hp_old). lia.
                 --- contradiction.
    + intros k Hk.
      destruct (Z_lt_ge_dec k output_size) as [Hk_old | Hk_new].
      * rewrite app_Znth1 by lia.
        pose proof (H15 k ltac:(lia)) as Hk_range.
        lia.
      * assert (k = output_size) by lia.
        subst k.
        rewrite H8.
        rewrite app_Znth2 by lia.
        rewrite Z.sub_diag.
        rewrite Znth0_cons.
        lia.
Qed. 

Lemma proof_of_p096_count_up_to_entail_wit_4_4 : p096_count_up_to_entail_wit_4_4.
Proof.
  pre_process.
  replace (j - 0) with j in H by lia.
  unfold count_up_to_state in H14.
  destruct H14 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
  unfold prime_test_state in H15.
  destruct H15 as [Hj_state [Hisp_state [Hnot_div Hhas_div]]].
  assert (Hnot_prime_i: ~ prime i).
  {
    intro Hi_prime.
    destruct (Hhas_div H17) as [k [Hk_range [Hk_le Hk_mod]]].
    pose proof (H16 k ltac:(lia)) as Hk_value_range.
    assert (Hdivisor_nonzero: Znth k output_l_2 0 <> 0) by lia.
    apply Zmod_divide in Hk_mod; [| exact Hdivisor_nonzero].
    pose proof (prime_divisors i Hi_prime (Znth k output_l_2 0) Hk_mod) as Hprime_div.
    lia.
  }
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    + unfold count_up_to_state.
      split; [lia|].
      split; [lia|].
      split.
      * intros p Hp_in.
        destruct (Hin p Hp_in) as [Hp_old_range Hp_old_prime].
        split; [lia| exact Hp_old_prime].
      * split.
        -- intros p Hp_range Hp_prime.
           destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
           ++ apply Hcomplete; try lia; exact Hp_prime.
           ++ assert (p = i) by lia. subst p. contradiction.
        -- split; assumption.
    + intros k Hk.
      specialize (H16 k ltac:(lia)). lia.
Qed. 

Lemma proof_of_p096_count_up_to_entail_wit_4_5 : p096_count_up_to_entail_wit_4_5.
Proof.
  pre_process.
  assert (Hj_eq_output: j = output_size) by lia.
  unfold count_up_to_state in H13.
  destruct H13 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
  unfold prime_test_state in H14.
  destruct H14 as [Hj_state [Hisp_state [Hnot_div Hhas_div]]].
  assert (Hnot_prime_i: ~ prime i).
  {
    intro Hi_prime.
    destruct (Hhas_div H16) as [k [Hk_range [Hk_le Hk_mod]]].
    pose proof (H15 k ltac:(lia)) as Hk_value_range.
    assert (Hdivisor_nonzero: Znth k output_l_2 0 <> 0) by lia.
    apply Zmod_divide in Hk_mod; [| exact Hdivisor_nonzero].
    pose proof (prime_divisors i Hi_prime (Znth k output_l_2 0) Hk_mod) as Hprime_div.
    lia.
  }
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    + unfold count_up_to_state.
      split; [lia|].
      split; [lia|].
      split.
      * intros p Hp_in.
        destruct (Hin p Hp_in) as [Hp_old_range Hp_old_prime].
        split; [lia| exact Hp_old_prime].
      * split.
        -- intros p Hp_range Hp_prime.
           destruct (Z_lt_ge_dec p i) as [Hp_lt_i | Hp_ge_i].
           ++ apply Hcomplete; try lia; exact Hp_prime.
           ++ assert (p = i) by lia. subst p. contradiction.
        -- split; assumption.
    + intros k Hk.
      specialize (H15 k ltac:(lia)). lia.
Qed. 

Lemma proof_of_p096_count_up_to_entail_wit_5_1 : p096_count_up_to_entail_wit_5_1.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data output_size n_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
    sep_apply store_int_undef_store_int.
    cancel (&( "i") # Int |->_).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
  - split_pures.
    all: dump_pre_spatial; try lia.
    unfold count_up_to_state in H9.
    unfold problem_96_spec.
    destruct H9 as [Hstate_i_min [Hlen_le [Hin [Hcomplete [Hsorted Hnodup]]]]].
    assert (i = n_pre) by lia. subst i.
    split; [lia|].
    split; [exact Hin|].
    split; [exact Hcomplete|].
    split; assumption.
Qed.

Lemma proof_of_p096_count_up_to_entail_wit_5_2 : p096_count_up_to_entail_wit_5_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply (IntArray.undef_full_split_to_undef_seg retval_2 0 n_pre).
  2: { lia. }
  rewrite (IntArray.undef_seg_empty retval_2 0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n_pre).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
  - split_pures.
    all: dump_pre_spatial; try (rewrite Zlength_nil; lia); try lia.
    unfold problem_96_spec; simpl.
    split; [lia|].
    split; [intros p Hp; inversion Hp|].
    split; [intros p Hp _; lia|].
    split; constructor.
Qed.

Lemma proof_of_p096_count_up_to_return_wit_1 : p096_count_up_to_return_wit_1.
Proof.
  pre_process.
  Exists data_2 output_l_2 output_size_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data_2 output_size_2 n_pre).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> output_size_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
  - split_pures.
    all: dump_pre_spatial; try lia.
    exact H6.
Qed.
