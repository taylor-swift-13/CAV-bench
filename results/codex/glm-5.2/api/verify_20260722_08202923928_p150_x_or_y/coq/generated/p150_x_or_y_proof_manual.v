Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Znumtheory.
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
From SimpleC.EE.CAV.verify_20260722_08202923928_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Require Import p150_x_or_y_lib.
Local Open Scope sac.

(* Safety witnesses 13-16: overflow check for i++ *)
Lemma proof_of_p150_x_or_y_safety_wit_13 : p150_x_or_y_safety_wit_13.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hnd.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hle.
    assert (Hsq : i * i <= n_pre) by (apply le_div_imp_sq_le; [lia | lia | exact Hle]).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_14 : p150_x_or_y_safety_wit_14.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hhsd.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hle.
    assert (Hsq : i * i <= n_pre) by (apply le_div_imp_sq_le; [lia | lia | exact Hle]).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_15 : p150_x_or_y_safety_wit_15.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hhsd.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hle.
    assert (Hsq : i * i <= n_pre) by (apply le_div_imp_sq_le; [lia | lia | exact Hle]).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_16 : p150_x_or_y_safety_wit_16.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hnd.
  split_pures.
  - dump_pre_spatial.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hle.
    assert (Hsq : i * i <= n_pre) by (apply le_div_imp_sq_le; [lia | lia | exact Hle]).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

(* Entailment witness 1: loop entry, i=2, isp=1 *)
Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof.
  intros y_pre x_pre n_pre.
  Intros_p H1. Intros_p H2. Intros_p H3. Intros_p H4.
  Intros_p H5. Intros_p H6. Intros_p H7.
  Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros d [Hd2 Hdlt]. lia.
Qed.

(* Entailment witness 2_1: n%i=0, isp=1, no_divisor_below -> isp=0, has_small_divisor *)
Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  intros n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hnd.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnmax.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (Hi_pos : 0 < i) by lia.
      assert (Hn_nonneg : 0 <= n_pre) by lia.
      rewrite (rem_mod_eq n_pre i Hn_nonneg Hi_pos) in Hmod.
      assert (Hdiv : (i | n_pre)) by (apply mod_zero_divide; [lia | exact Hmod]).
      rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hle.
      assert (Hsq : i * i <= n_pre) by (apply le_div_imp_sq_le; [lia | lia | exact Hle]).
      exists i. split; [lia | split; [exact Hdiv | exact Hsq]].
Qed.

(* Entailment witness 2_2: n%i=0, isp=0, has_small_divisor -> isp=0, has_small_divisor *)
Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  intros n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hhsd.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnmax.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      destruct Hhsd as [d [[Hd2 Hdlt] [Hddiv Hdsq]]].
      exists d. split; [lia | split; [exact Hddiv | exact Hdsq]].
Qed.

(* Entailment witness 2_3: n%i<>0, isp=0, has_small_divisor -> isp=0, has_small_divisor *)
Lemma proof_of_p150_x_or_y_entail_wit_2_3 : p150_x_or_y_entail_wit_2_3.
Proof.
  intros n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hhsd.
  Right.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnmax.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hisp.
    + dump_pre_spatial.
      destruct Hhsd as [d [[Hd2 Hdlt] [Hddiv Hdsq]]].
      exists d. split; [lia | split; [exact Hddiv | exact Hdsq]].
Qed.

(* Entailment witness 2_4: n%i<>0, isp=1, no_divisor_below -> isp=1, no_divisor_below *)
Lemma proof_of_p150_x_or_y_entail_wit_2_4 : p150_x_or_y_entail_wit_2_4.
Proof.
  intros n_pre isp i.
  Intros_p Hmod. Intros_p Hle. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hnd.
  Left.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hnmax.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hisp.
    + dump_pre_spatial.
      intros d [Hd2 Hdlt].
      destruct (Z.eq_dec d i) as [Hdeq | Hdne].
      * subst d.
        assert (Hi_pos : 0 < i) by lia.
        assert (Hn_nonneg : 0 <= n_pre) by lia.
      rewrite (rem_mod_eq n_pre i Hn_nonneg Hi_pos) in Hmod.
        apply mod_not_zero_not_divide; [lia | exact Hmod].
      * apply Hnd. split; [lia | lia].
Qed.

(* Return witness 1: isp=0, return y, need problem_150_spec(n,x,y,y) *)
Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hgt. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hhsd. Intros_p Hisp0.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro Hprime. exfalso.
      assert (Hnp : ~ prime n_pre) by (apply (has_small_divisor_not_prime n_pre i); [lia | exact Hhsd]).
      apply Hnp. exact Hprime.
    + intro Hj. reflexivity.
Qed.

(* Return witness 2: isp=1, return x, need problem_150_spec(n,x,y,x) *)
Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  intros y_pre x_pre n_pre isp i.
  Intros_p Hgt. Intros_p Hn2. Intros_p Hnmax.
  Intros_p Hi2. Intros_p Hisp. Intros_p Hnd. Intros_p Hispne0.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_nonneg : 0 <= n_pre) by lia.
    rewrite (quot_div_eq n_pre i Hn_nonneg Hi_pos) in Hgt.
    assert (Hsq : i * i > n_pre) by (apply gt_div_imp_sq_gt; [lia | lia | exact Hgt]).
    assert (Hprime : prime n_pre) by (apply (no_divisor_below_prime n_pre i); [lia | lia | exact Hsq | exact Hnd]).
    unfold problem_150_spec.
    split.
    + intro Hj. reflexivity.
    + intro Hnp. exfalso. apply Hnp. exact Hprime.
Qed.
