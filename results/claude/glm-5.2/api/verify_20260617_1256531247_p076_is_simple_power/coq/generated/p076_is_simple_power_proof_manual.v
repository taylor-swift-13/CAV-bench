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
From SimpleC.EE.CAV.verify_20260617_1256531247_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  unfold sp_inv.
  repeat (split_pure_spatial || split_pures).
  - cancel emp.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. split; [lia | split; [rewrite Z.pow_0_r; reflexivity | intros k Hk; lia]].
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  unfold sp_inv in *.
  destruct H11 as [Hc_nonneg [Hp Hprev]].
  repeat (split_pure_spatial || split_pures).
  - cancel emp.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. nia.
  - dump_pre_spatial. split; [lia | split].
    + rewrite Hp.
      replace (count + 1) with (Z.succ count) by lia.
      rewrite Z.pow_succ_r by lia.
      nia.
    + intros k Hk.
      destruct (Z_lt_dec k count) as [Hlt | Hnlt].
      * apply Hprev. lia.
      * assert (k = count) by lia.
        subst k. rewrite <- Hp. exact H.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  unfold sp_inv in *.
  unfold is_simple_power_spec.
  destruct H9 as [Hc [Hp Hprev]].
  repeat (split_pure_spatial || split_pures).
  - cancel emp.
  - dump_pre_spatial.
    split.
    + intro Hfalse. exfalso. apply Hfalse. reflexivity.
    + intros [k Hk].
      set (z := Z.of_nat k) in *.
      destruct (Z_lt_dec z count) as [Hlt | Hge].
      * exfalso.
        apply (Hprev z); lia.
      * assert (Hle : n_pre ^ count <= n_pre ^ z).
        { apply Z.pow_le_mono_r; lia. }
        rewrite <- Hp in Hle.
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  unfold sp_inv in *.
  unfold is_simple_power_spec.
  destruct H10 as [Hc [Hp Hprev]].
  assert (Hcount : count = 100) by lia.
  subst count.
  repeat (split_pure_spatial || split_pures).
  - cancel emp.
  - dump_pre_spatial.
    split.
    + intro Hfalse. exfalso. apply Hfalse. reflexivity.
    + intros [k Hk].
      set (z := Z.of_nat k) in *.
      destruct (Z_lt_dec z 100) as [Hlt | Hge].
      * exfalso.
        apply (Hprev z); lia.
      * destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn1].
        -- subst n_pre.
           exfalso.
           apply (Hprev 0); try lia.
           rewrite Z.pow_0_r. subst z. rewrite Z.pow_1_l in Hk by lia. symmetry. exact Hk.
        -- assert (Hn2 : 2 <= n_pre) by lia.
           assert (Hbase : 2147483647 < 2 ^ 100) by (vm_compute; reflexivity).
           assert (Hmono_base : 2 ^ 100 <= n_pre ^ 100).
           { apply Z.pow_le_mono_l. lia. }
           assert (Hmono_exp : n_pre ^ 100 <= n_pre ^ z).
           { apply Z.pow_le_mono_r; lia. }
           assert (Hbig : 2147483647 < n_pre ^ z).
           { eapply Z.lt_le_trans; [exact Hbase |].
             eapply Z.le_trans; [exact Hmono_base | exact Hmono_exp]. }
           rewrite Hk in H2.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  unfold sp_inv in *.
  unfold is_simple_power_spec.
  destruct H11 as [Hc [Hp Hprev]].
  repeat (split_pure_spatial || split_pures).
  - cancel emp.
  - dump_pre_spatial.
    split.
    + intros _. exists (Z.to_nat count). rewrite Z2Nat.id by lia. lia.
    + intros _. lia.
Qed.
