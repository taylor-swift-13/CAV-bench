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
From SimpleC.EE.CAV.verify_20260702_23580811059_p076_is_simple_power Require Import p076_is_simple_power_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p076_is_simple_power.
Local Open Scope sac.

Lemma Z_pow_ge_1 : forall n d, 1 <= n -> 0 <= d -> 1 <= n ^ d.
Proof.
  intros n d Hn Hd.
  remember (Z.to_nat d) as m.
  assert (Hdm : d = Z.of_nat m). {
    subst m. rewrite Z2Nat.id; lia.
  }
  rewrite Hdm.
  clear Hdm Heqm.
  induction m.
  - rewrite Z.pow_0_r. lia.
  - rewrite Nat2Z.inj_succ.
    rewrite Z.pow_succ_r by (apply Nat2Z.is_nonneg).
    nia.
Qed.

Lemma proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Proof.
  unfold p076_is_simple_power_safety_wit_5.
  intros n_pre x_pre count p m H.
  unfold derivable1, andp in H.
  destruct H as [Hneq Hrest].
  destruct Hrest as [Hcnt Hrest].
  destruct Hrest as [Hle Hrest].
  destruct Hrest as [Hx1 Hrest].
  destruct Hrest as [Hx2 Hrest].
  destruct Hrest as [Hn1 Hrest].
  destruct Hrest as [Hn2 Hrest].
  destruct Hrest as [Hxn Hrest].
  destruct Hrest as [Hsp Hspatial].
  assert (Hneq' : p <> x_pre). { exact Hneq. }
  assert (Hcnt' : count < 100). { exact Hcnt. }
  assert (Hle' : p <= x_pre). { exact Hle. }
  assert (Hx1' : 1 <= x_pre). { exact Hx1. }
  assert (Hx2' : x_pre <= INT_MAX). { exact Hx2. }
  assert (Hn1' : 1 <= n_pre). { exact Hn1. }
  assert (Hn2' : n_pre <= INT_MAX). { exact Hn2. }
  assert (Hxn' : x_pre * n_pre <= INT_MAX). { exact Hxn. }
  assert (Hsp' : sp_inv x_pre n_pre count p). { exact Hsp. }
  clear Hneq Hcnt Hle Hx1 Hx2 Hn1 Hn2 Hxn Hsp.
  unfold andp, CRules.coq_prop.
  simpl.
  split.
  apply Z.le_trans with (x_pre * n_pre).
  apply Zmult_le_compat_r.
  exact Hle'.
  apply Z.le_trans with 1; [repeat constructor | exact Hn1'].
  exact Hxn'.
  unfold sp_inv in Hsp'.
  destruct Hsp' as [Hcnt0 [Hp Hforall]].
  rewrite Hp.
  apply Z.le_trans with 0; [repeat constructor |].
  apply Z.mul_nonneg_nonneg.
  apply Z.pow_nonneg.
  apply Z.le_trans with 1; [repeat constructor | exact Hn1'].
  apply Z.le_trans with 1; [repeat constructor | exact Hn1'].
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      unfold sp_inv.
      split; [| split].
      * lia.
      * rewrite Z.pow_0_r. reflexivity.
      * intros k [Hk Hk']. lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold sp_inv in *.
      destruct H7 as [Hcount [Hp Hforall]].
      unfold sp_inv.
      split; [| split].
      * lia.
      * rewrite Hp. replace (count + 1) with (Z.succ count) by lia.
        rewrite Z.pow_succ_r by lia. apply Z.mul_comm.
      * intros k [Hk Hk'].
        assert (k = count \/ k < count) as [Hkeq | Hklt] by lia.
        -- subst k. rewrite <- Hp. exact H.
        -- apply Hforall. lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec in *.
    match goal with
    | H: sp_inv _ _ _ _ |- _ => unfold sp_inv in H; destruct H as [Hcount [Hp Hforall]]
    end.
    split.
    + intros H0contra. exfalso. apply H0contra. reflexivity.
    + intros [k Hk].
      assert (Hn_ge_2 : 2 <= n_pre). {
        destruct (Z.le_gt_cases 2 n_pre); [assumption |].
        assert (n_pre = 1) by lia.
        subst n_pre.
        rewrite Z.pow_1_l in Hp.
        - lia.
        - lia.
      }
      assert (Z.of_nat k < count \/ count <= Z.of_nat k) as [Hlt | Hge] by lia.
      * specialize (Hforall (Z.of_nat k) (conj (Nat2Z.is_nonneg k) Hlt)).
        rewrite Hk in Hforall.
        exfalso. apply Hforall. reflexivity.
      * assert (n_pre ^ Z.of_nat k >= n_pre ^ count). {
          assert (Heq: Z.of_nat k = count + (Z.of_nat k - count)) by lia.
          rewrite Heq at 1.
          rewrite Z.pow_add_r by lia.
          assert (1 <= n_pre ^ (Z.of_nat k - count)) by
            (apply Z_pow_ge_1; lia).
          nia.
        }
        assert (Htmp: n_pre ^ count > x_pre) by lia.
        rewrite Hk in Htmp.
        exfalso.
        apply (Z.lt_irrefl (n_pre ^ Z.of_nat k)).
        apply (Z.lt_le_trans _ (n_pre ^ count) _); [apply Z.gt_lt; exact Htmp | apply Z.ge_le; exact H5].
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec in *.
    match goal with
    | H: sp_inv _ _ _ _ |- _ => unfold sp_inv in H; destruct H as [Hcount [Hp Hforall]]
    end.
    split.
    + intros H0contra. exfalso. apply H0contra. reflexivity.
    + intros [k Hk].
      assert (Hn_eq_1 : n_pre = 1). {
        destruct (Z.le_gt_cases 2 n_pre).
        - assert (2 ^ count <= n_pre ^ count). {
            apply Z.pow_le_mono_l; lia.
          }
          assert (2 ^ 100 <= 2 ^ count). {
            assert (0 < 2) by lia.
            assert (2 ^ 100 <= 2 ^ count). {
              (* 2^100 <= 2^count since count >= 100 *)
              clear -H Hcount.
              assert (Heq: count = 100 + (count - 100)) by lia.
              rewrite Heq.
              rewrite Z.pow_add_r by lia.
              assert (1 <= 2 ^ (count - 100)). {
                apply Z_pow_ge_1; lia.
              }
              nia.
            }
            assumption.
          }
          assert (2 ^ 100 > INT_MAX). {
            compute. lia.
          }
          assert (n_pre ^ count > INT_MAX) by lia.
          assert (p <= x_pre) by auto.
          assert (x_pre <= INT_MAX) by auto.
          lia.
        - assert (1 <= n_pre) by auto. lia.
      }
      subst n_pre.
      assert (x_pre > 1). {
        assert (p = 1). {
          rewrite Z.pow_1_l in Hp; [exact Hp | lia].
        }
        destruct (Z.le_gt_cases x_pre 1).
        - assert (x_pre = 1) by lia.
          subst x_pre.
          assert (H0lt : 0 < count) by lia.
          assert (Hbad := Hforall 0 (conj (Z.le_refl 0) H0lt)).
          rewrite Z.pow_0_r, Z.pow_1_l in Hbad by (apply Nat2Z.is_nonneg).
          exfalso. apply Hbad. reflexivity.
        - lia.
      }
      rewrite Z.pow_1_l in Hk by (apply Nat2Z.is_nonneg).
      lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_simple_power_spec in *.
    match goal with
    | H: sp_inv _ _ _ _ |- _ => unfold sp_inv in H; destruct H as [Hcount [Hp Hforall]]
    end.
    split.
    + intros _. exists (Z.to_nat count).
      rewrite Z2Nat.id by lia.
      rewrite <- Hp.
      symmetry. exact H.
    + intros _. lia.
Qed.
