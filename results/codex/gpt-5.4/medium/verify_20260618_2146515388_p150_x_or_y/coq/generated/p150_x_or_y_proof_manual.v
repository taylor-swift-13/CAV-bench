Require Import Coq.ZArith.ZArith.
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
From SimpleC.EE.CAV.verify_20260618_2146515388_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_19 : p150_x_or_y_safety_wit_19.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hmul_quot : 0 <= i * (n_pre ÷ i) <= n_pre).
    { apply Z.mul_quot_le; nia. }
    assert (Hisq_le_n : i * i <= n_pre).
    {
      destruct Hmul_quot as [_ Hmul_quot].
      eapply Z.le_trans.
      2: exact Hmul_quot.
      apply Z.mul_le_mono_nonneg_l; lia.
    }
    assert (Hi1_le_n : i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_20 : p150_x_or_y_safety_wit_20.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hmul_quot : 0 <= i * (n_pre ÷ i) <= n_pre).
    { apply Z.mul_quot_le; nia. }
    assert (Hisq_le_n : i * i <= n_pre).
    {
      destruct Hmul_quot as [_ Hmul_quot].
      eapply Z.le_trans.
      2: exact Hmul_quot.
      apply Z.mul_le_mono_nonneg_l; lia.
    }
    assert (Hi1_le_n : i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_21 : p150_x_or_y_safety_wit_21.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hmul_quot : 0 <= i * (n_pre ÷ i) <= n_pre).
    { apply Z.mul_quot_le; nia. }
    assert (Hisq_le_n : i * i <= n_pre).
    {
      destruct Hmul_quot as [_ Hmul_quot].
      eapply Z.le_trans.
      2: exact Hmul_quot.
      apply Z.mul_le_mono_nonneg_l; lia.
    }
    assert (Hi1_le_n : i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_22 : p150_x_or_y_safety_wit_22.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hmul_quot : 0 <= i * (n_pre ÷ i) <= n_pre).
    { apply Z.mul_quot_le; nia. }
    assert (Hisq_le_n : i * i <= n_pre).
    {
      destruct Hmul_quot as [_ Hmul_quot].
      eapply Z.le_trans.
      2: exact Hmul_quot.
      apply Z.mul_le_mono_nonneg_l; lia.
    }
    assert (Hi1_le_n : i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  repeat split_pures.
  Right. Right. Right.
  exists i.
  repeat split_pures.
  all: try (dump_pre_spatial; nia).
  cancel.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  repeat split_pures.
  Right. Right. Right.
  exists d_3.
  repeat split_pures.
  all: try (dump_pre_spatial; nia).
  cancel.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  pre_process.
  repeat split_pures.
  Right. Right. Right.
  exists d_3.
  repeat split_pures.
  all: try (dump_pre_spatial; nia).
  cancel.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  pre_process.
  repeat split_pures.
  Left.
  repeat split_pures.
  all: try (dump_pre_spatial; nia).
  - dump_pre_spatial.
    intros d Hd.
    assert (d < i \/ d = i) by nia.
    destruct H12 as [Hlt | Heq].
    + apply H11; nia.
    + subst d. exact H.
  - cancel.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  assert (Hd_sq : d * d <= n_pre).
  {
    assert (d * d <= d * (n_pre / d)) by (apply Z.mul_le_mono_nonneg_l; nia).
    eapply Z.le_trans; [exact H1 |].
    apply Z.mul_div_le; nia.
  }
  assert (Hd_lt_n : d < n_pre) by nia.
  assert (Hnotprime : ~ prime n_pre).
  {
    intro Hprime.
    apply prime_alt in Hprime.
    destruct Hprime as [_ Hprime].
    assert (Hd_div : (d | n_pre)).
    {
      apply Z.mod_divide; nia.
    }
    apply (Hprime d); assumption || nia.
  }
  split_pure_spatial.
  - cancel emp.
  - unfold problem_150_spec.
    split.
    + intros Hprime. exfalso. apply Hnotprime. exact Hprime.
    + intros _. reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  assert (Hprime' : prime' n_pre).
  {
    split.
    - nia.
    - intros m Hm Hm_div.
      destruct Hm as [Hm_lower Hm_upper].
      destruct (Z_lt_ge_dec m i) as [Hm_lt_i | Hm_ge_i].
      + assert (Hmod_nz : n_pre mod m <> 0) by (apply H; nia).
        assert (Hmod_z : n_pre mod m = 0) by (apply Zdivide_mod; exact Hm_div).
        lia.
      + apply Z.divide_alt in Hm_div.
        destruct Hm_div as [q Hq].
        assert (Hq_ge_2 : 2 <= q) by nia.
        assert (Hq_le_div : q <= n_pre / i).
        {
          apply Z.div_le_lower_bound; nia.
        }
        assert (Hq_lt_i : q < i) by nia.
        assert (Hmod_nz : n_pre mod q <> 0) by (apply H; nia).
        assert (Hq_div : (q | n_pre)).
        {
          exists m. nia.
        }
        assert (Hmod_z : n_pre mod q = 0) by (apply Zdivide_mod; exact Hq_div).
        lia.
  }
  assert (Hprime : prime n_pre).
  {
    apply prime_alt.
    exact Hprime'.
  }
  split_pure_spatial.
  - cancel emp.
  - unfold problem_150_spec.
    split.
    + intros _. reflexivity.
    + intros Hnotprime. exfalso. apply Hnotprime. exact Hprime.
Qed.
