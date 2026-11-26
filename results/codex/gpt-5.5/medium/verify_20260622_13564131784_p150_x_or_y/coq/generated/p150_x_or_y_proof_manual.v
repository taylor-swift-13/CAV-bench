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
From SimpleC.EE.CAV.verify_20260622_13564131784_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_le_n : i <= n_pre).
  { rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia. }
  Left.
  Exists d_3.
  split_pure_spatial.
  - cancel emp.
  - split_pures; (dump_pre_spatial; try lia; try assumption).
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi_le_n : i <= n_pre).
  { rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia. }
  assert (Hi_lt_n : i < n_pre).
  { rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia. }
  Left.
  Exists i.
  split_pure_spatial.
  - cancel emp.
  - split_pures; (dump_pre_spatial; try lia; try assumption).
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hi_le_n : i <= n_pre).
  { rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia. }
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures; try solve [dump_pre_spatial; lia | dump_pre_spatial; assumption].
    dump_pre_spatial.
    intros d_3 [Hd_low Hd_lt].
    assert (d_3 < i \/ d_3 = i) as [Hd_old | Hd_eq] by lia.
    + apply H10. lia.
    + subst d_3. exact H.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hi_le_n : i <= n_pre).
  { rewrite Z.quot_div_nonneg in H0 by lia.
    assert (i * (n_pre / i) <= n_pre) by (apply Z.mul_div_le; lia).
    assert (i * i <= i * (n_pre / i)) by (apply Z.mul_le_mono_nonneg_l; lia).
    nia. }
  Left.
  Exists d_3.
  split_pure_spatial.
  - cancel emp.
  - split_pures; (dump_pre_spatial; try lia; try assumption).
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro Hprime.
      assert (Hnot_prime : ~ Znumtheory.prime n_pre).
      { intro Hprime'.
        pose proof (Znumtheory.prime_divisors n_pre Hprime' d) as Hdivs.
        assert (Hdivide : (d | n_pre)).
        { apply Z.rem_divide; lia. }
        specialize (Hdivs Hdivide).
        destruct Hdivs as [Hbad | [Hbad | [Hbad | Hbad]]]; lia. }
      contradiction.
    + intro Hnot_prime_assumption. reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  assert (Hprime : Znumtheory.prime n_pre).
  {
    destruct (Znumtheory.prime_dec n_pre) as [Hprime | Hnot_prime]; [exact Hprime |].
    destruct (Znumtheory.not_prime_divide n_pre) as [d [[Hd_low Hd_high] Hd_div]]; [lia | exact Hnot_prime |].
    assert (Hd_pos : 0 < d) by lia.
    destruct (Z_lt_ge_dec d i) as [Hd_lt_i | Hd_ge_i].
    - exfalso.
      specialize (H9 d).
      apply H9; [lia |].
      apply Z.rem_divide; [lia | exact Hd_div].
    - set (q := n_pre / d).
      assert (Hn_eq : n_pre = d * q).
      { subst q. apply Znumtheory.Zdivide_Zdiv_eq; [lia | exact Hd_div]. }
      assert (Hq_div : (q | n_pre)).
      { exists d. lia. }
      assert (Hq_low : 2 <= q).
      { nia. }
      assert (Hq_lt_i : q < i).
      {
        rewrite Z.quot_div_nonneg in H by lia.
        subst q.
        assert (n_pre / d <= n_pre / i).
        { apply Z.div_le_compat_l; lia. }
        lia.
      }
      exfalso.
      specialize (H9 q).
      apply H9; [lia |].
      apply Z.rem_divide; [lia | exact Hq_div].
  }
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro Hprime_assumption. reflexivity.
    + intro Hnot_prime. contradiction.
Qed.
