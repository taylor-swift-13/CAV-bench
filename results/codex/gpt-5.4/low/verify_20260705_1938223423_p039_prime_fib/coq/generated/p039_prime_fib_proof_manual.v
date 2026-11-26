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
From SimpleC.EE.CAV.verify_20260705_1938223423_p039_prime_fib Require Import p039_prime_fib_goal.
From SimpleC.EE.CAV.verify_20260705_1938223423_p039_prime_fib Require Import p039_prime_fib_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_1938223423_p039_prime_fib.coins_39.
Local Open Scope sac.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_1 : prime_fib_safety_wit_5_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5_split_goal_2 : prime_fib_safety_wit_5_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_5 : prime_fib_safety_wit_5.
Proof.
  right.
  pre_process.
  entailer!.
  all: unfold pf_state in PreH4; nia.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_1 : prime_fib_safety_wit_8_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_safety_wit_8_split_goal_2 : prime_fib_safety_wit_8_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_safety_wit_8 : prime_fib_safety_wit_8.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_1_split_goal_1 : prime_fib_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold pf_state, problem_39_pre_z in *.
  firstorder nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_1 : prime_fib_entail_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold pf_state, problem_39_pre_z in *.
  firstorder nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_1 : prime_fib_entail_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_2 : prime_fib_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_3 : prime_fib_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2_split_goal_4 : prime_fib_entail_wit_2_split_goal_4.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in PreH4.
  nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_2 : prime_fib_entail_wit_2.
Proof.
  right.
  pre_process.
  entailer!.
  all: unfold pf_state in PreH4; firstorder nia.
Qed.

Lemma proof_of_prime_fib_entail_wit_3_split_goal_1 : prime_fib_entail_wit_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_3 : prime_fib_entail_wit_3.
Proof.
  right.
  pre_process.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1_split_goal_1 : prime_fib_entail_wit_4_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in *.
  destruct PreH8 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - right; left; repeat split; lia.
  - right; right; left; repeat split; lia.
  - right; right; right; left. split; [lia|left; repeat split; lia].
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - right; right; right; right. split; [lia|left; repeat split; lia].
  - exfalso. assert (Hk : 2 <= 3 < w) by nia.
    pose proof (PreH11 PreH19 3 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 5 < w) by nia.
    pose proof (PreH11 PreH19 5 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_1 : prime_fib_entail_wit_4_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold pf_state in *.
  destruct PreH8 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - right; left; repeat split; lia.
  - right; right; left; repeat split; lia.
  - right; right; right; left. split; [lia|left; repeat split; lia].
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - right; right; right; right. split; [lia|left; repeat split; lia].
  - exfalso. assert (Hk : 2 <= 3 < w) by nia.
    pose proof (PreH11 PreH19 3 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 5 < w) by nia.
    pose proof (PreH11 PreH19 5 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. lia.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2_split_goal_1 : prime_fib_entail_wit_4_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply pf_state_composite_transition; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_2 : prime_fib_entail_wit_4_2.
Proof.
  right.
  pre_process.
  entailer!.
  eapply pf_state_composite_transition; eauto.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3_split_goal_1 : prime_fib_entail_wit_4_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold pf_state in *.
  destruct PreH9 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - exfalso; nia.
  - exfalso; nia.
  - assert (w = 2) by nia. subst. vm_compute in PreH2. discriminate.
  - right; right; right; left. split; [lia|right; repeat split; lia].
  - assert (w = 2 \/ w = 3) by nia.
    destruct H; subst; vm_compute in PreH2; discriminate.
  - right; right; right; right. split; [lia|right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; right; repeat split; lia].
  - assert (w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/ w = 8 \/ w = 9) by nia.
    destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
      vm_compute in PreH2; discriminate.
Qed.

Lemma proof_of_prime_fib_entail_wit_4_3 : prime_fib_entail_wit_4_3.
Proof.
  right.
  pre_process.
  entailer!.
  unfold pf_state in *.
  destruct PreH9 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - exfalso; nia.
  - exfalso; nia.
  - assert (w = 2) by nia. subst. vm_compute in PreH2. discriminate.
  - right; right; right; left. split; [lia|right; repeat split; lia].
  - assert (w = 2 \/ w = 3) by nia.
    destruct H; subst; vm_compute in PreH2; discriminate.
  - right; right; right; right. split; [lia|right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; left; repeat split; lia].
  - right; right; right; right. split; [lia|right; right; right; repeat split; lia].
  - assert (w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/ w = 8 \/ w = 9) by nia.
    destruct H as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]];
      vm_compute in PreH2; discriminate.
Qed.

Lemma proof_of_prime_fib_return_wit_1_split_goal_1 : prime_fib_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold pf_state, prime_fib_spec in *.
  destruct PreH8 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - subst n_pre. now simpl in *.
  - subst n_pre. now simpl in *.
  - subst n_pre. now simpl in *.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - subst n_pre. now simpl in *.
  - exfalso. assert (Hk : 2 <= 3 < w) by nia.
    pose proof (PreH11 PreH19 3 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 5 < w) by nia.
    pose proof (PreH11 PreH19 5 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - subst n_pre. now simpl in *.
Qed.

Lemma proof_of_prime_fib_return_wit_1 : prime_fib_return_wit_1.
Proof.
  right.
  pre_process.
  entailer!.
  unfold pf_state, prime_fib_spec in *.
  destruct PreH8 as [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [-> ->]]
    | [[-> [[-> ->] | [-> ->]]]
    | [-> [[-> ->] | [[-> ->] | [[-> ->] | [-> ->]]]]]]]]].
  - subst n_pre. now simpl in *.
  - subst n_pre. now simpl in *.
  - subst n_pre. now simpl in *.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - subst n_pre. now simpl in *.
  - exfalso. assert (Hk : 2 <= 3 < w) by nia.
    pose proof (PreH11 PreH19 3 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 2 < w) by nia.
    pose proof (PreH11 PreH19 2 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - exfalso. assert (Hk : 2 <= 5 < w) by nia.
    pose proof (PreH11 PreH19 5 Hk) as Hmod. vm_compute in Hmod. contradiction.
  - subst n_pre. now simpl in *.
Qed.
