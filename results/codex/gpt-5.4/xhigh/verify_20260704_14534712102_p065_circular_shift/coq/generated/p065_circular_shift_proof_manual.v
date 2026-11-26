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
From SimpleC.EE.CAV.verify_20260704_14534712102_p065_circular_shift Require Import p065_circular_shift_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import base_conversion_lib.
Require Import p065_circular_shift.
Local Open Scope sac.

Lemma proof_of_p065_circular_shift_safety_wit_13 : p065_circular_shift_safety_wit_13.
Proof.
  pre_process.
  entailer!.
  assert (Hdigits_bound : forall t : Z, 0 < t -> Zlength (base_digits t 10) <= t).
  {
    pose (P := fun n base (res : list Z) => base = 10 -> 0 < n -> Zlength res <= n).
    assert (Hind : forall n base, P n base (base_digits n base)).
    {
      apply (base_digits_ind P).
      - intros n0 base Hbase Heq _.
        apply Z.leb_le in Hbase.
        lia.
      - intros n0 base Hbase Hnpos Heq Hpos.
        apply Z.leb_gt in Hbase.
        apply Z.leb_le in Hnpos.
        lia.
      - intros n0 base Hbase Hnpos Hlt Heq Hpos.
        subst base.
        rewrite Zlength_correct.
        simpl.
        lia.
      - intros n0 base Hbase Hnpos Hlt IH Heq Hpos.
        subst base.
        rewrite Zlength_correct.
        rewrite length_app.
        rewrite Nat2Z.inj_add.
        simpl.
        apply Z.ltb_ge in Hlt.
        assert (Hdiv_pos : 0 < n0 / 10) by (apply Z.div_str_pos; lia).
        assert (Hdiv_bound : n0 / 10 <= n0 - 1).
        {
          apply Z.div_le_upper_bound; lia.
        }
        specialize (IH eq_refl Hdiv_pos).
        rewrite Zlength_correct in IH.
        lia.
    }
    intros t Ht.
    specialize (Hind t 10).
    unfold P in Hind.
    apply Hind; [reflexivity | exact Ht].
  }
  assert (Hrem_pos : 1 <= Zlength (base_digits_pos tmp 10)).
  {
    unfold base_digits_pos.
    assert (Htmp_posb : Z.leb tmp 0 = false) by (apply Z.leb_gt; lia).
    rewrite Htmp_posb.
    rewrite base_digits_equation.
    rewrite Htmp_posb.
    simpl.
    destruct (Z.ltb tmp 10) eqn:Hlt.
    - rewrite Zlength_correct.
      simpl.
      lia.
    - rewrite Zlength_correct.
      rewrite length_app.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
  }
  assert (Horig_bound : Zlength (base_digits_pos x_pre 10) <= x_pre).
  {
    unfold base_digits_pos.
    assert (Hxposb : Z.leb x_pre 0 = false) by (apply Z.leb_gt; lia).
    rewrite Hxposb.
    apply Hdigits_bound.
    lia.
  }
  unfold base_count_state in H7.
  destruct H7 as [_ [_ Hcount]].
  lia.
Qed.

Lemma proof_of_p065_circular_shift_safety_wit_23 : p065_circular_shift_safety_wit_23.
Proof.
  pre_process.
  entailer!.
  - assert (Hrem : 0 <= Z.rem tmp 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hrem_lo Hrem_hi].
    assert (H48 : 48 <= 48 + Z.rem tmp 10) by lia.
    eapply Z.le_trans with (m := 48); [lia | exact H48].
  - assert (Hrem : 0 <= Z.rem tmp 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hrem as [Hrem_lo Hrem_hi].
    assert (H57 : 48 + Z.rem tmp 10 <= 57) by lia.
    eapply Z.le_trans with (m := 57); [exact H57 | lia].
Qed.

Lemma proof_of_p065_circular_shift_safety_wit_37 : p065_circular_shift_safety_wit_37.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_safety_wit_38 : p065_circular_shift_safety_wit_38.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_1 : p065_circular_shift_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - repeat cancel.
  - unfold base_count_state.
    lia.
Qed.

Lemma proof_of_p065_circular_shift_entail_wit_2 : p065_circular_shift_entail_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_3 : p065_circular_shift_entail_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_4 : p065_circular_shift_entail_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_5 : p065_circular_shift_entail_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_6 : p065_circular_shift_entail_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_8 : p065_circular_shift_entail_wit_8.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_9 : p065_circular_shift_entail_wit_9.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_10_1 : p065_circular_shift_entail_wit_10_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_10_2 : p065_circular_shift_entail_wit_10_2.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_12 : p065_circular_shift_entail_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_13 : p065_circular_shift_entail_wit_13.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_14 : p065_circular_shift_entail_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_15_1 : p065_circular_shift_entail_wit_15_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_15_2 : p065_circular_shift_entail_wit_15_2.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_16 : p065_circular_shift_entail_wit_16.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_17_1 : p065_circular_shift_entail_wit_17_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_17_2 : p065_circular_shift_entail_wit_17_2.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_entail_wit_18 : p065_circular_shift_entail_wit_18.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_return_wit_1 : p065_circular_shift_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p065_circular_shift_partial_solve_wit_6_pure : p065_circular_shift_partial_solve_wit_6_pure.
Proof.
  pre_process.
  split_pures.
  dump_pre_spatial; lia.
Qed.
