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
From SimpleC.EE.CAV.verify_20260705_00235427984_p076_is_simple_power Require Import p076_is_simple_power_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p076_is_simple_power.
Local Open Scope sac.

Lemma proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  rename H into Hx1.
  rename H0 into Hxmax.
  rename H1 into Hn1.
  rename H2 into Hnmax.
  rename H3 into Hmul.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try nia.
  unfold sp_inv.
  repeat split; try lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  rename H into Hneq.
  rename H0 into Hcountlt.
  rename H1 into Hplex.
  rename H2 into Hx1.
  rename H3 into Hxmax.
  rename H4 into Hn1.
  rename H5 into Hnmax.
  rename H6 into Hmul.
  rename H7 into Hcount0.
  rename H8 into Hcountle100.
  rename H9 into Hp1.
  rename H10 into Hplemul.
  rename H11 into Hinv.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try nia.
  unfold sp_inv in Hinv |- *.
  destruct Hinv as [Hinv_count0 [Hp Hprev]].
  repeat split; try lia.
  - replace (count + 1) with (Z.succ count) by lia.
    rewrite Z.pow_succ_r by lia.
    rewrite <- Hp.
    ring.
  - intros k Hk.
    destruct (Z_lt_ge_dec k count) as [Hlt | Hge].
    + apply Hprev.
      lia.
    + assert (k = count) by lia.
      subst k.
      rewrite <- Hp.
      exact Hneq.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  rename H into Hpgt.
  rename H0 into Hx1.
  rename H1 into Hxmax.
  rename H2 into Hn1.
  rename H3 into Hnmax.
  rename H4 into Hmul.
  rename H5 into Hcount0.
  rename H6 into Hcountle100.
  rename H7 into Hp1.
  rename H8 into Hplemul.
  rename H9 into Hinv.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try nia.
  unfold sp_inv in Hinv.
  destruct Hinv as [Hinv_count0 [Hp Hprev]].
  unfold is_simple_power_spec.
  split.
  - intro Hfalse.
    contradiction.
  - intros [k Hxpow].
    destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
    + assert (n_pre ^ Z.of_nat k <> x_pre) as Hkneq.
      { apply Hprev.
        lia.
      }
      rewrite Hxpow in Hkneq.
      contradiction.
    + assert (n_pre ^ count <= n_pre ^ Z.of_nat k) as Hpowmono by
        (apply Z.pow_le_mono_r; lia).
      rewrite <- Hxpow in Hpowmono.
      rewrite <- Hp in Hpowmono.
      lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  rename H into Hcountge.
  rename H0 into Hplex.
  rename H1 into Hx1.
  rename H2 into Hxmax.
  rename H3 into Hn1.
  rename H4 into Hnmax.
  rename H5 into Hmul.
  rename H6 into Hcount0.
  rename H7 into Hcountle100.
  rename H8 into Hp1.
  rename H9 into Hplemul.
  rename H10 into Hinv.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try nia.
  unfold sp_inv in Hinv.
  destruct Hinv as [Hinv_count0 [Hp Hprev]].
  assert (Hcounteq : count = 100) by lia.
  unfold is_simple_power_spec.
  split.
  - intro Hfalse.
    contradiction.
  - intros [k Hxpow].
    destruct (Z.eq_dec n_pre 1) as [Hn1eq | Hn1neq].
    + assert (n_pre ^ 0 <> x_pre).
      { apply Hprev.
        lia.
      }
      rewrite Hn1eq in H.
      rewrite Z.pow_0_r in H.
      rewrite Hn1eq in Hxpow.
      rewrite Z.pow_1_l in Hxpow by lia.
      rewrite Hxpow in H.
      contradiction.
    + assert (Hn2 : 2 <= n_pre) by lia.
      assert (p = n_pre ^ 100) as Hp100.
      { rewrite Hcounteq in Hp.
        exact Hp.
      }
      assert (Hp_le_max : p <= INT_MAX).
      { eapply Z.le_trans.
        - exact Hplex.
        - exact Hxmax.
      }
      assert (n_pre ^ 100 <= INT_MAX) as Hpow_le.
      { rewrite <- Hp100.
        exact Hp_le_max.
      }
      assert (2 ^ 100 <= n_pre ^ 100) as Htwo_le.
      { apply Z.pow_le_mono_l.
        lia.
      }
      assert (INT_MAX < 2 ^ 100) as Hbig.
      { vm_compute.
        lia.
      }
      lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  rename H into Hpeq.
  rename H0 into Hcountlt.
  rename H1 into Hplex.
  rename H2 into Hx1.
  rename H3 into Hxmax.
  rename H4 into Hn1.
  rename H5 into Hnmax.
  rename H6 into Hmul.
  rename H7 into Hcount0.
  rename H8 into Hcountle100.
  rename H9 into Hp1.
  rename H10 into Hplemul.
  rename H11 into Hinv.
  repeat (split_pure_spatial || split_pures).
  all: try cancel.
  all: try dump_pre_spatial.
  all: try assumption.
  all: try lia.
  all: try nia.
  unfold sp_inv in Hinv.
  destruct Hinv as [Hinv_count0 [Hp Hprev]].
  unfold is_simple_power_spec.
  split.
  - intro Hret_nonzero.
    exists (Z.to_nat count).
    rewrite Z2Nat.id by lia.
    rewrite <- Hpeq.
    exact Hp.
  - intro Hspec.
    lia.
Qed.
