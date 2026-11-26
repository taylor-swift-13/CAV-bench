Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_14534118811_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_safety_wit_12 : p155_even_odd_count_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in H7.
    destruct H7 as [_ [Hn2 [Hn1 [fuel [_ [_ Hlen]]]]]].
    unfold Zabs in *.
    pose proof (Zlength_nonneg (c_digits_fuel fuel w)) as Hzl.
    lia.
  - dump_pre_spatial.
    unfold digit_count_state in H7.
    destruct H7 as [_ [_ [Hn1 _]]].
    unfold Zabs in *.
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_safety_wit_14 : p155_even_odd_count_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold digit_count_state in H7.
    destruct H7 as [_ [Hn2 [Hn1 [fuel [_ [_ Hlen]]]]]].
    unfold Zabs in *.
    pose proof (Zlength_nonneg (c_digits_fuel fuel w)) as Hzl.
    lia.
  - dump_pre_spatial.
    unfold digit_count_state in H7.
    destruct H7 as [_ [Hn2 _]].
    unfold Zabs in *.
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      exact H2.
    + dump_pre_spatial.
      exact H3.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rename H into Hneq.
      rename H0 into Habs.
      unfold Zabs in Habs.
      assert (Hnonneg : 0 <= retval) by lia.
      assert (Hlen :
        forall fuel n,
          0 <= n ->
          Zlength (c_digits_fuel fuel n) <= Z.of_nat fuel).
      {
        induction fuel; intros n Hn; simpl.
        - rewrite Zlength_nil. lia.
        - rewrite Z.abs_eq by lia.
          destruct (n =? 0) eqn:Hz.
          + rewrite Zlength_nil. lia.
          + rewrite Zlength_cons.
            specialize (IHfuel (n ÷ 10)).
            assert (0 <= n ÷ 10) by (apply Z.quot_pos; lia).
            lia.
      }
      unfold digit_count_state.
      repeat split; try lia.
      exists (Z.to_nat retval + 1)%nat.
      split.
      * right. lia.
      * split.
        { unfold count_result_c, c_digits.
          rewrite <- Habs.
          destruct (retval =? 0) eqn:Hz.
          - apply Z.eqb_eq in Hz. contradiction.
          - reflexivity. }
        { specialize (Hlen (Z.to_nat retval + 1)%nat retval Hnonneg).
          replace (Z.abs num_pre + 1) with (retval + 1) by lia.
          replace (Z.of_nat (Z.to_nat retval + 1)) with (retval + 1) in Hlen by (rewrite Nat2Z.inj_add, Z2Nat.id; lia).
          lia. }
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      exact H2.
    + dump_pre_spatial.
      exact H3.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      rename H into Hzero.
      rename H0 into Habs.
      unfold Zabs in Habs.
      unfold digit_count_state.
      repeat split; try lia.
      exists 1%nat.
      split.
      * left. lia.
      * split.
        { unfold count_result_c, c_digits.
          rewrite <- Habs.
          subst retval.
          rewrite Z.eqb_refl.
          reflexivity. }
        { unfold Zabs in Habs.
          subst retval.
          rewrite Zlength_nil.
          lia. }
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      exact H2.
    + dump_pre_spatial.
      exact H3.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      rename H into Hodd.
      unfold digit_count_state in H7.
      destruct H7 as [Hw0 [Hn2 [Hn1 [fuel [[Hwzero | Hwfuel] [Hcount Hlen]]]]]].
      { lia. }
      destruct fuel as [| fuel'].
      { lia. }
      unfold Zabs in *.
      unfold digit_count_state.
      split.
      { apply Z.quot_pos; lia. }
      split.
      { exact Hn2. }
      split.
      { lia. }
      * exists fuel'.
        split.
        { right.
          pose proof (Z.quot_lt w 10) as Hq.
          lia. }
        split.
        { cbn [c_digits_fuel] in Hcount.
          unfold count_digits_c at 1 in Hcount.
          simpl in Hcount.
          rewrite Z.abs_eq in Hcount by lia.
          replace (w =? 0) with false in Hcount.
          2: { symmetry. apply Z.eqb_neq. lia. }
          replace (Z.eqb ((w % 10) % 2) 1) with true in Hcount.
          2: { symmetry. apply Z.eqb_eq. exact Hodd. }
          exact Hcount. }
        { cbn [c_digits_fuel] in Hlen.
          rewrite Z.abs_eq in Hlen by lia.
          replace (w =? 0) with false in Hlen.
          2: { symmetry. apply Z.eqb_neq. lia. }
          rewrite Zlength_cons in Hlen.
          lia. }
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      exact H1.
    + dump_pre_spatial.
      exact H2.
    + dump_pre_spatial.
      exact H3.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10) as Hrem.
      lia.
    + dump_pre_spatial.
      rename H into Heven.
      unfold digit_count_state in H7.
      destruct H7 as [Hw0 [Hn2 [Hn1 [fuel [[Hwzero | Hwfuel] [Hcount Hlen]]]]]].
      { lia. }
      destruct fuel as [| fuel'].
      { lia. }
      unfold Zabs in *.
      unfold digit_count_state.
      split.
      { apply Z.quot_pos; lia. }
      split.
      { lia. }
      split.
      { exact Hn1. }
      * exists fuel'.
        split.
        { right.
          pose proof (Z.quot_lt w 10) as Hq.
          lia. }
        split.
        { cbn [c_digits_fuel] in Hcount.
          unfold count_digits_c at 1 in Hcount.
          simpl in Hcount.
          rewrite Z.abs_eq in Hcount by lia.
          replace (w =? 0) with false in Hcount.
          2: { symmetry. apply Z.eqb_neq. lia. }
          replace (Z.eqb ((w % 10) % 2) 1) with false in Hcount.
          2: { symmetry. apply Z.eqb_neq. exact Heven. }
          exact Hcount. }
        { cbn [c_digits_fuel] in Hlen.
          rewrite Z.abs_eq in Hlen by lia.
          replace (w =? 0) with false in Hlen.
          2: { symmetry. apply Z.eqb_neq. lia. }
          rewrite Zlength_cons in Hlen.
          lia. }
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists (n2 :: n1 :: nil).
  Exists 2.
  Exists retval_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 1 n1).
    sep_apply (IntArray.seg_single retval_2 0 n2).
    sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2 (n2 :: nil) (n1 :: nil)).
    2: lia.
    change ((n2 :: nil) ++ (n1 :: nil)) with (n2 :: n1 :: nil).
    sep_apply (IntArray.seg_to_full retval_2 0 2 (n2 :: n1 :: nil)).
    replace (retval_2 + 0 * sizeof ( INT )) with retval_2 by lia.
    rewrite Z.sub_0_r.
    cancel (IntArray.full retval_2 2 (n2 :: n1 :: nil)).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - split_pures.
    + dump_pre_spatial.
      exact H0.
    + dump_pre_spatial.
      exact H.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      unfold digit_count_state in H8.
      destruct H8 as [Hw0 [Hn2 [Hn1 [fuel [Hwcase [Hcount Hlen]]]]]].
      assert (Hwz : w = 0) by lia.
      subst w.
      assert (Hbridge_fuel :
        forall (fuel : nat) (x : Z),
          0 <= x ->
          c_digits_fuel fuel x = to_digits_fuel_nonzero fuel x).
      {
        intro fuel0.
        induction fuel0 as [| fuel0 IH]; intros z Hz; simpl.
        - reflexivity.
        - rewrite Z.abs_eq by lia.
          destruct (z =? 0) eqn:Hzero.
          + reflexivity.
          + rewrite Z.rem_mod_nonneg by lia.
            rewrite Z.quot_div_nonneg by lia.
            f_equal.
            apply IH.
            apply Z.div_pos; lia.
      }
      assert (Hto_digits_abs :
        forall (fuel : nat) (x : Z),
          to_digits_fuel_nonzero fuel x = to_digits_fuel_nonzero fuel (Z.abs x)).
      {
        intros fuel0 x0.
        induction fuel0 as [|fuel0 IH]; simpl.
        - reflexivity.
        - assert (Habsabs : Z.abs (Z.abs x0) = Z.abs x0).
          { rewrite Z.abs_eq; [reflexivity | apply Z.abs_nonneg]. }
          rewrite Habsabs.
          remember (Z.abs x0) as p eqn:Hp.
          destruct (p =? 0) eqn:Hzero.
          + reflexivity.
          + reflexivity.
      }
      assert (Hcount_bridge :
        forall digits e o,
          (forall z, In z digits -> 0 <= z) ->
          count_digits_c digits (Z.of_nat e) (Z.of_nat o) =
            let acc := count_digits_acc digits (e, o) in
            (Z.of_nat (fst acc), Z.of_nat (snd acc))).
      {
        induction digits as [| a digits IH]; intros e o Hnonneg; simpl.
        - reflexivity.
        - assert (Ha : 0 <= a) by (apply Hnonneg; simpl; auto).
          assert (Htail : forall z : Z, In z digits -> 0 <= z).
          { intros z Hz. apply Hnonneg. simpl. auto. }
          rewrite Z.rem_mod_nonneg by lia.
          rewrite Zmod_even.
          destruct (Z.even a) eqn:Heven.
          + specialize (IH (S e) o Htail).
            simpl.
            replace (Z.of_nat (S e)) with (Z.of_nat e + 1) in IH by (rewrite Nat2Z.inj_succ; lia).
            exact IH.
          + specialize (IH e (S o) Htail).
            simpl.
            replace (Z.of_nat (S o)) with (Z.of_nat o + 1) in IH by (rewrite Nat2Z.inj_succ; lia).
            exact IH.
      }
      assert (Hc_digits_eq : c_digits num_pre = to_digits num_pre).
      {
        unfold c_digits, to_digits.
        destruct (Z.abs num_pre =? 0) eqn:Hz.
        - reflexivity.
        - rewrite Hbridge_fuel by apply Z.abs_nonneg.
          symmetry.
          apply Hto_digits_abs.
      }
      assert (Hto_digits_fuel_nonneg :
        forall (fuel : nat) (x z : Z),
          In z (to_digits_fuel_nonzero fuel x) ->
          0 <= z).
      {
        intro fuel0.
        induction fuel0 as [|fuel0 IH]; intros x z Hz; simpl in Hz.
        - exact (False_rect _ Hz).
        - set (p := Z.abs x) in *.
          destruct (p =? 0) eqn:Hzero.
          + exact (False_rect _ Hz).
          + destruct Hz as [Hz | Hz].
            * subst z. subst p.
              pose proof (Z.mod_pos_bound (Z.abs x) 10). lia.
            * apply (IH (p / 10) z Hz).
      }
      assert (Hto_digits_nonneg :
        forall z, In z (to_digits num_pre) -> 0 <= z).
      {
        unfold to_digits.
        destruct (Z.abs num_pre =? 0) eqn:Hzabs.
        - intros z Hz.
          simpl in Hz.
          destruct Hz as [-> | []].
          lia.
        - intros z Hz.
          apply (Hto_digits_fuel_nonneg (Z.to_nat (Z.abs num_pre) + 1)%nat num_pre z Hz).
      }
      assert (Hspec_pair :
        count_result_c num_pre =
          (Z.of_nat (fst (even_odd_count_impl num_pre)),
           Z.of_nat (snd (even_odd_count_impl num_pre)))).
      {
        unfold count_result_c, even_odd_count_impl.
        rewrite Hc_digits_eq.
        remember (to_digits num_pre) as digits eqn:Hd.
        replace 0 with (Z.of_nat 0%nat) by reflexivity.
        replace 0 with (Z.of_nat 0%nat) by reflexivity.
        rewrite (Hcount_bridge digits 0%nat 0%nat).
        2: {
          intros z Hz.
          subst digits.
          apply Hto_digits_nonneg.
          exact Hz.
        }
        reflexivity.
      }
      assert (Hdigits0 : c_digits_fuel fuel 0 = nil).
      {
        destruct fuel; reflexivity.
      }
      rewrite Hdigits0 in Hcount.
      rewrite <- Hcount in Hspec_pair.
      assert (Hnat_pair :
        (Z.to_nat n2, Z.to_nat n1) = even_odd_count_impl num_pre).
      {
        apply (f_equal (fun p => (Z.to_nat (fst p), Z.to_nat (snd p)))) in Hspec_pair.
        simpl in Hspec_pair.
        rewrite Nat2Z.id in Hspec_pair.
        rewrite Nat2Z.id in Hspec_pair.
        destruct (even_odd_count_impl num_pre) as [even_nat odd_nat] eqn:Heoc.
        simpl in Hspec_pair.
        exact Hspec_pair.
      }
      assert (Hout :
        n2 :: n1 :: nil =
          Z.of_nat (Z.to_nat n2) :: Z.of_nat (Z.to_nat n1) :: nil).
      {
        rewrite Z2Nat.id by lia.
        rewrite Z2Nat.id by lia.
        reflexivity.
      }
      unfold problem_155_spec.
      exists (Z.to_nat n2).
      exists (Z.to_nat n1).
      exact (conj Hout Hnat_pair).
Qed.
