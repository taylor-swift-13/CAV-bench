Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260717_02445215197_p062_derivative Require Import p062_derivative_goal.
Require Import p062_derivative.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import naive_C_Rules.
Local Open Scope sac.

(** Helper lemmas about derivative_from_62 and list prefixes. *)

Lemma derivative_from_62_app (k : Z) (l : list Z) (x : Z) :
  derivative_from_62 k (l ++ (x :: nil)) = derivative_from_62 k l ++ ((k + Zlength l) * x :: nil).
Proof.
  revert k.
  induction l; intros k.
  - simpl. rewrite Zlength_nil. rewrite Z.add_0_r. reflexivity.
  - simpl. rewrite IHl. rewrite Zlength_cons.
    replace ((k + Z.succ (Zlength l)) * x) with ((k + 1 + Zlength l) * x).
    + reflexivity.
    + rewrite <- Z.add_1_r. ring.
Qed.

Lemma Zlength_firstn_le (A : Type) (n : nat) (l : list A) :
  (n <= length l)%nat -> Zlength (firstn n l) = Z.of_nat n.
Proof.
  intros H.
  rewrite Zlength_correct.
  rewrite length_firstn.
  rewrite Nat.min_l by auto.
  reflexivity.
Qed.

Lemma Zlength_tl (l : list Z) :
  l <> nil -> Zlength (tl l) = Zlength l - 1.
Proof.
  destruct l; simpl; intros H.
  - contradiction H. reflexivity.
  - rewrite Zlength_cons. lia.
Qed.

Lemma Znth_tl_lt (l : list Z) (i : Z) :
  1 <= i -> i < Zlength l -> Znth i l 0 = Znth (i - 1) (tl l) 0.
Proof.
  unfold Znth.
  destruct l as [| a l']; simpl; intros Hi1 Hi2.
  - destruct (Z.to_nat i); destruct (Z.to_nat (i - 1)); reflexivity.
  - destruct (Z.to_nat i) eqn:Hi0.
    + exfalso. lia.
    + replace (Z.to_nat (i - 1)) with n by lia.
      reflexivity.
Qed.

Lemma firstn_S_app2 (A : Type) (n : nat) (l : list A) (d : A) :
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  revert l.
  induction n; intros l Hlen.
  - destruct l; simpl in *; try lia. reflexivity.
  - destruct l; simpl in *; try lia.
    rewrite IHn by lia. reflexivity.
Qed.

Lemma prefix_extend (input : list Z) (i : Z) :
  1 <= i ->
  i < Zlength input ->
  derivative_from_62 1 (firstn (Z.to_nat i) (tl input)) =
  derivative_from_62 1 (firstn (Z.to_nat (i - 1)) (tl input)) ++ (i * Znth i input 0 :: nil).
Proof.
  intros Hi1 Hi2.
  assert (Hne : input <> nil).
  { destruct input.
    - simpl in *. rewrite Zlength_nil in Hi2. exfalso. lia.
    - red; intros H; discriminate H. }
  set (n := Z.to_nat (i - 1)) in *.
  assert (Heq : Z.to_nat i = S n) by (unfold n; rewrite <- Z2Nat.inj_succ; lia).
  assert (Hn : (n < length (tl input))%nat).
  { apply Nat2Z.inj_lt. rewrite <- Zlength_correct. rewrite Zlength_tl by exact Hne.
    unfold n. rewrite Z2Nat.id by lia. lia. }
  assert (Hnth : Znth i input 0 = Znth (Z.of_nat n) (tl input) 0).
  {
    replace (Z.of_nat n) with (i - 1) by (unfold n; rewrite Z2Nat.id; lia).
    apply Znth_tl_lt; (exact Hne || lia).
  }
  rewrite Heq.
  rewrite firstn_S_app2 with (d := 0) by lia.
  rewrite derivative_from_62_app.
  assert (Htail : (i * Znth i input 0 :: nil) = ((1 + Zlength (firstn n (tl input))) * nth n (tl input) 0 :: nil)).
  { unfold n in *. rewrite Zlength_firstn_le by lia. rewrite Hnth.
    rewrite Z2Nat.id by lia. replace (1 + (i - 1)) with i by lia. reflexivity. }
  rewrite Htail.
  reflexivity.
Qed.

Lemma firstn_all_Z (A : Type) (n : Z) (l : list A) :
  0 <= n -> Zlength l <= n -> firstn (Z.to_nat n) l = l.
Proof.
  intros Hn Hlen.
  apply firstn_all2.
  apply Nat2Z.inj_le.
  rewrite <- Zlength_correct.
  rewrite Z2Nat.id by lia.
  lia.
Qed.

(** Manual witness proofs. *)

Lemma proof_of_derivative_safety_wit_4 : derivative_safety_wit_4.
Proof.
  pre_process.
  unfold problem_62_pre_z in PreH6.
  destruct PreH6 as [Hne Hb].
  assert (Hi : 1 <= i < Zlength input) by (rewrite PreH4; lia).
  specialize (Hb i Hi).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_derivative_entail_wit_1 : derivative_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out_pre (xs_size_pre - 1)).
  rewrite (IntArray.seg_empty out_pre 0 0).
  split_pure_spatial.
  - simpl in *.
    cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.undef_seg out_pre 0 (xs_size_pre - 1)).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + exact PreH3.
    + rewrite Zlength_nil. lia.
    + exact PreH4.
    + unfold problem_62_prefix_z. reflexivity.
    + reflexivity.
Qed.

Lemma proof_of_derivative_entail_wit_2 : derivative_entail_wit_2.
Proof.
  pre_process.
  Exists (app output_prefix_2 (cons (i * (Znth i input 0)) nil)).
  split_pure_spatial.
  - assert (Hidx1 : (i - 1) + 1 = i) by lia.
    assert (Hidx2 : (i + 1) - 1 = i) by lia.
    rewrite Hidx1, Hidx2.
    cancel (IntArray.seg out_pre 0 i (app output_prefix_2 (cons (i * (Znth i input 0)) nil))).
    cancel (IntArray.undef_seg out_pre i (xs_size_pre - 1)).
    cancel (IntArray.full xs_pre xs_size_pre input).
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + exact PreH4.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + exact PreH6.
    + unfold problem_62_prefix_z in PreH7 |-*.
      assert (Hidx3 : (i + 1) - 1 = i) by lia.
      rewrite Hidx3.
      assert (Hpi1 : 1 <= i) by exact PreH2.
      assert (Hpi2 : i < Zlength input) by (rewrite PreH4; lia).
      pose proof (prefix_extend input i Hpi1 Hpi2) as Hext.
      rewrite PreH7.
      rewrite <- Hext.
      reflexivity.
Qed.

Lemma proof_of_derivative_return_wit_1 : derivative_return_wit_1.
Proof.
  pre_process.
  Exists output_prefix.
  assert (Hi : i = xs_size_pre) by lia.
  split_pure_spatial.
  - rewrite Hi in *.
    rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full out_pre 0 (xs_size_pre - 1) output_prefix).
    replace (out_pre + 0 * sizeof (INT)) with out_pre by lia.
    replace (xs_size_pre - 1 - 0) with (xs_size_pre - 1) by lia.
    cancel (IntArray.full xs_pre xs_size_pre input).
    cancel (IntArray.full out_pre (xs_size_pre - 1) output_prefix).
  - split_pures; dump_pre_spatial.
    + reflexivity.
    + rewrite Hi in PreH5. lia.
    + rewrite Hi in *.
      unfold problem_62_prefix_z in PreH7.
      unfold problem_62_spec_z.
      rewrite PreH7.
      assert (Hlen : Zlength (tl input) = xs_size_pre - 1).
      { rewrite (Zlength_tl input) by (destruct PreH6 as [Hne _]; exact Hne).
        rewrite PreH4. lia. }
      rewrite <- Hlen.
      rewrite firstn_all_Z by lia.
      reflexivity.
Qed.

