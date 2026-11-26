Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260622_13550814932_p025_factorize Require Import p025_factorize_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260622_13550814932_p025_factorize.deps.p025_factorize.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma zprod_app : forall l1 l2,
  zprod (l1 ++ l2) = (zprod l1 * zprod l2)%Z.
Proof.
  unfold zprod. induction l1; intros; cbn [fold_right app].
  - destruct (fold_right Z.mul 1 l2); reflexivity.
  - rewrite IHl1. rewrite Z.mul_assoc. reflexivity.
Qed.

Lemma Forall_le_trans : forall (a b : Z) l,
  a <= b ->
  Forall (fun x => x <= a) l ->
  Forall (fun x => x <= b) l.
Proof.
  intros. eapply Forall_impl; [|exact H0]. simpl. intros. lia.
Qed.

Lemma Sorted_snoc : forall (l : list Z) a,
  Sorted Z.le l ->
  Forall (fun x => x <= a) l ->
  Sorted Z.le (l ++ a :: nil).
Proof.
  induction l; simpl; intros.
  - constructor. constructor. constructor.
  - inversion H; subst.
    inversion H0; subst.
    constructor.
    + apply IHl; auto.
    + destruct l; simpl in *.
      * constructor. auto.
      * inversion H4. subst. constructor. auto.
Qed.

(* If 2 <= n, i > 0, i <= Z.quot n i, then i * i <= n. *)
Lemma quot_lower_bound : forall n i,
  0 <= n -> 0 < i ->
  i <= Z.quot n i ->
  i * i <= n.
Proof.
  intros.
  pose proof Z.quot_rem' n i.
  pose proof Z.rem_bound_pos n i ltac:(lia) ltac:(lia).
  nia.
Qed.

(* Z.rem n d = 0 iff d divides n (for d > 0, n >= 0) *)
Lemma rem_zero_div : forall n d,
  0 < d -> 0 <= n ->
  Z.rem n d = 0 ->
  exists k, n = d * k /\ 0 <= k.
Proof.
  intros.
  exists (Z.quot n d).
  pose proof Z.quot_rem' n d.
  pose proof Z.quot_pos n d ltac:(lia) ltac:(lia).
  split; [lia | lia].
Qed.

Lemma div_rem_zero : forall n d k,
  0 < d -> n = d * k -> Z.rem n d = 0.
Proof.
  intros. subst.
  rewrite Z.mul_comm.
  apply Z.rem_mul. lia.
Qed.

(* Conversions between nat mod and Z mod *)
Lemma nat_mod_to_Z_mod : forall (a b : nat),
  (b > 0)%nat ->
  Z.of_nat (a mod b) = (Z.of_nat a) mod (Z.of_nat b).
Proof.
  intros. apply Nat2Z.inj_mod.
Qed.

(* For positives, Z.rem = Z.modulo. *)
Lemma rem_mod_eq : forall n d,
  0 <= n -> 0 < d ->
  Z.rem n d = (n mod d)%Z.
Proof.
  intros. apply Z.rem_mod_nonneg; lia.
Qed.

(* If n mod d = 0 (nat) and 2 <= d <= n, then Z.rem (Z.of_nat n) (Z.of_nat d) = 0. *)
Lemma nat_div_to_zrem : forall (n d : nat),
  (d > 0)%nat ->
  (n mod d = 0)%nat ->
  Z.rem (Z.of_nat n) (Z.of_nat d) = 0.
Proof.
  intros.
  rewrite rem_mod_eq by lia.
  rewrite <- nat_mod_to_Z_mod by auto.
  rewrite H0. reflexivity.
Qed.

(* If Z.rem n d = 0 (with n,d positive in Z), then (Z.to_nat n) mod (Z.to_nat d) = 0. *)
Lemma zrem_to_nat_mod : forall n d,
  0 <= n -> 0 < d ->
  Z.rem n d = 0 ->
  (Z.to_nat n mod Z.to_nat d = 0)%nat.
Proof.
  intros.
  destruct (Nat.eq_dec (Z.to_nat n mod Z.to_nat d) 0) as [Heq | Hne]; auto.
  exfalso.
  assert (Hdpos : (Z.to_nat d > 0)%nat) by lia.
  pose proof nat_mod_to_Z_mod (Z.to_nat n) (Z.to_nat d) Hdpos as Hm.
  rewrite Z2Nat.id in Hm by lia.
  rewrite Z2Nat.id in Hm by lia.
  rewrite <- (rem_mod_eq n d H H0) in Hm.
  rewrite H1 in Hm.
  assert (Hzero : (Z.to_nat n mod Z.to_nat d = 0)%nat).
  { destruct (Z.to_nat n mod Z.to_nat d)%nat eqn:Heqm; auto.
    exfalso. simpl in Hm. lia. }
  contradiction.
Qed.

(* The key primality lemma: given no_small_factor n i and i > n / i (Z.quot),
   then n is prime. *)
Lemma zprime_of_loop_exit : forall n0 n i factors,
  factorize_loop_state n0 n i factors ->
  i > Z.quot n i ->
  zprime n.
Proof.
  intros n0 n i factors Hst Hexit.
  unfold factorize_loop_state in Hst.
  destruct Hst as [Hn [Hi [Hfn [Hflen [Hprod [Hsort [Hzp [Hfli [Hfln Hnsf]]]]]]]]].
  unfold zprime. unfold IsPrime.
  split.
  - (* 1 < Z.to_nat n *)
    assert (Z.to_nat 2 <= Z.to_nat n)%nat by (apply Z2Nat.inj_le; lia).
    change (Z.to_nat 2) with 2%nat in H. lia.
  - intros d Hmod.
    (* Case analysis on d *)
    destruct (Nat.eq_dec d 0) as [Hd0 | Hd0].
    { subst d. simpl in Hmod.
      (* n mod 0 = n in Coq nat *)
      assert (Z.to_nat n = 0)%nat by (rewrite <- Hmod; reflexivity).
      assert (Z.to_nat n >= 2)%nat.
      { assert (Z.to_nat 2 <= Z.to_nat n)%nat by (apply Z2Nat.inj_le; lia).
        change (Z.to_nat 2) with 2%nat in H0. lia. }
      lia. }
    destruct (Nat.eq_dec d 1) as [Hd1 | Hd1].
    { left; auto. }
    destruct (Nat.eq_dec d (Z.to_nat n)) as [Hdn | Hdn].
    { right; auto. }
    exfalso.
    (* So 2 <= d, d <> 1, d <> Z.to_nat n *)
    assert (Hdge2 : (d >= 2)%nat) by lia.
    (* Check if d > Z.to_nat n -- then n mod d = n, which contradicts Hmod *)
    destruct (Nat.lt_ge_cases (Z.to_nat n) d) as [Hdlt | Hdge].
    { (* Z.to_nat n < d, so n mod d = n *)
      assert (Z.to_nat n mod d = Z.to_nat n)%nat by (apply Nat.mod_small; auto).
      rewrite H in Hmod.
      assert (Z.to_nat n >= 2)%nat.
      { assert (Z.to_nat 2 <= Z.to_nat n)%nat by (apply Z2Nat.inj_le; lia).
        change (Z.to_nat 2) with 2%nat in H0. lia. }
      lia. }
    (* So 2 <= d <= Z.to_nat n, d < Z.to_nat n *)
    assert (Hdlt : (d < Z.to_nat n)%nat) by lia.
    (* d divides Z.to_nat n -> Z.of_nat d divides n in Z *)
    set (d' := Z.of_nat d).
    assert (Hd'_pos : 0 < d') by (subst d'; lia).
    assert (Hd'_lt_n : d' < n).
    { subst d'. rewrite <- (Z2Nat.id n) by lia. apply Nat2Z.inj_lt; auto. }
    assert (Hd'_ge2 : 2 <= d').
    { subst d'. change 2 with (Z.of_nat 2). apply Nat2Z.inj_le; lia. }
    (* d divides n *)
    assert (Hrem : Z.rem n d' = 0).
    { subst d'.
      rewrite rem_mod_eq by lia.
      rewrite <- (Z2Nat.id n) at 1 by lia.
      rewrite <- nat_mod_to_Z_mod by lia.
      rewrite Hmod. reflexivity. }
    (* Case on d' < i or d' >= i *)
    destruct (Z_lt_le_dec d' i) as [Hdi | Hdi].
    { (* d' < i, contradicts no_small_factor *)
      unfold no_small_factor in Hnsf.
      apply (Hnsf d'); [lia | exact Hrem]. }
    (* d' >= i. Then k := n/d' satisfies k * d' = n, k >= 2 (since d' < n), k < i. *)
    pose proof rem_zero_div n d' Hd'_pos ltac:(lia) Hrem as [k [Hkeq Hkpos]].
    assert (Hkne : k <> 0).
    { intro. subst k. rewrite Z.mul_0_r in Hkeq. lia. }
    assert (Hk_pos : 0 < k) by lia.
    assert (Hkne1 : k <> 1).
    { intro. subst k. rewrite Z.mul_1_r in Hkeq. lia. }
    assert (Hkge2 : 2 <= k) by lia.
    (* k = n / d' <= n / i <= i - 1 < i *)
    assert (Hki : k <= Z.quot n i).
    { (* k * d' = n, d' >= i, so k = n / d' (Z.quot when divisible). *)
      assert (Hkqn : k = Z.quot n d').
      { rewrite Hkeq. rewrite (Z.mul_comm d' k). rewrite Z.quot_mul; lia. }
      rewrite Hkqn.
      apply Z.quot_le_compat_l; try lia. }
    assert (Hk_lt_i : k < i) by lia.
    (* Apply no_small_factor at k *)
    unfold no_small_factor in Hnsf.
    apply (Hnsf k); [lia | ].
    apply (div_rem_zero n k d'); [lia | ].
    rewrite Hkeq. ring.
Qed.

(* Primality of a found factor: given i divides n, no_small_factor n i, 2 <= i,
   then zprime i. *)
Lemma zprime_of_factor : forall n i,
  2 <= i -> 2 <= n -> i <= n ->
  Z.rem n i = 0 ->
  no_small_factor n i ->
  zprime i.
Proof.
  intros n i Hi Hn Hin Hdiv Hno.
  unfold zprime. unfold IsPrime.
  split.
  - assert (Z.to_nat 2 <= Z.to_nat i)%nat by (apply Z2Nat.inj_le; lia).
    change (Z.to_nat 2) with 2%nat in H. lia.
  - intros d Hmod.
    destruct (Nat.eq_dec d 0) as [Hd0 | Hd0].
    { subst d. simpl in Hmod.
      assert (Z.to_nat i = 0)%nat by (rewrite <- Hmod; reflexivity).
      assert (Z.to_nat i >= 2)%nat.
      { assert (Z.to_nat 2 <= Z.to_nat i)%nat by (apply Z2Nat.inj_le; lia).
        change (Z.to_nat 2) with 2%nat in H0. lia. }
      lia. }
    destruct (Nat.eq_dec d 1) as [Hd1 | Hd1].
    { left; auto. }
    destruct (Nat.eq_dec d (Z.to_nat i)) as [Hdn | Hdn].
    { right; auto. }
    exfalso.
    assert (Hdge2 : (d >= 2)%nat) by lia.
    destruct (Nat.lt_ge_cases (Z.to_nat i) d) as [Hdlt | Hdge].
    { assert (Z.to_nat i mod d = Z.to_nat i)%nat by (apply Nat.mod_small; auto).
      rewrite H in Hmod.
      assert (Z.to_nat i >= 2)%nat.
      { assert (Z.to_nat 2 <= Z.to_nat i)%nat by (apply Z2Nat.inj_le; lia).
        change (Z.to_nat 2) with 2%nat in H0. lia. }
      lia. }
    assert (Hdlt : (d < Z.to_nat i)%nat) by lia.
    set (d' := Z.of_nat d).
    assert (Hd'_pos : 0 < d') by (subst d'; lia).
    assert (Hd'_lt_i : d' < i).
    { subst d'. rewrite <- (Z2Nat.id i) by lia. apply Nat2Z.inj_lt; auto. }
    assert (Hd'_ge2 : 2 <= d').
    { subst d'. change 2 with (Z.of_nat 2). apply Nat2Z.inj_le; lia. }
    (* d' divides i. So d' divides n (since i divides n). *)
    assert (Hrem_i : Z.rem i d' = 0).
    { subst d'.
      rewrite rem_mod_eq by lia.
      rewrite <- (Z2Nat.id i) at 1 by lia.
      rewrite <- nat_mod_to_Z_mod by lia.
      rewrite Hmod. reflexivity. }
    pose proof rem_zero_div i d' Hd'_pos ltac:(lia) Hrem_i as [k [Hkeq Hkpos]].
    pose proof rem_zero_div n i ltac:(lia) ltac:(lia) Hdiv as [m [Hmeq Hmpos]].
    (* n = i * m = (d' * k) * m = d' * (k * m) *)
    assert (Hn_div : n = d' * (k * m)) by (subst; ring).
    assert (Hrem_n : Z.rem n d' = 0).
    { apply (div_rem_zero n d' (k * m)); [exact Hd'_pos | exact Hn_div]. }
    unfold no_small_factor in Hno.
    apply (Hno d'); [lia | exact Hrem_n].
Qed.

(* ===== Main lemmas ===== *)

Lemma IntArray_undef_full_split : forall x n,
  IntArray.undef_full x n |-- IntArray.seg x 0 0 nil ** IntArray.undef_seg x 0 n.
Proof.
  intros.
  eapply derivable1_trans.
  - apply (IntArray.undef_full_to_undef_seg x n).
  - rewrite logic_equiv_sepcon_comm.
    apply sepcon_cancel_res_emp.
    pose proof (IntArray.seg_empty x 0 0) as [_ Hs].
    eapply derivable1_trans; [|exact Hs].
    entailer!.
Qed.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  rewrite Zlength_nil.
  assert (Hn0 : n_pre = n0) by lia. subst n_pre.
  sep_apply (IntArray_undef_full_split retval_2 n0).
  entailer!.
  unfold factorize_loop_state.
  repeat split.
  all: try (apply Z.le_refl; fail).
  all: try (exact H2; fail).
  all: try (apply Forall_nil; fail).
  - unfold zprod; simpl; apply Z.mul_1_l.
  - apply Sorted_nil.
  - unfold no_small_factor. intros d [Hd1 Hd2]. lia.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  unfold factorize_loop_state in H8.
  destruct H8 as [Hn [Hi [Hflen [Hfn0 [Hprod [Hsort [Hzp [Hfli [Hfln Hnsf]]]]]]]]].
  (* Need i*i <= n from i <= n/i *)
  assert (Hii_n : i * i <= n) by (apply quot_lower_bound; lia).
  (* New n = n/i, new i = i (after i-1 then i+1) *)
  set (n' := Z.quot n i).
  assert (Hn'_ge_i : n' >= i).
  { subst n'. lia. }
  assert (Hn'_ge2 : 2 <= n') by lia.
  assert (Hn'_le_n : n' <= n).
  { subst n'. apply (Z.quot_le_upper_bound n i n); nia. }
  (* n = n' * i (since i divides n) *)
  pose proof rem_zero_div n i ltac:(lia) ltac:(lia) H as [m [Hneq Hmpos]].
  assert (Hm_eq_n' : m = n').
  { subst n'. rewrite Hneq.
    rewrite (Z.mul_comm i m).
    assert (Hi0 : i <> 0) by lia.
    rewrite (Z.quot_mul m i Hi0).
    reflexivity. }
  subst m.
  assert (Hzprime_i : zprime i) by (apply (zprime_of_factor n i); auto; lia).
  Exists (factors_2 ++ i :: nil).
  entailer!.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - replace ((i - 1) + 1) with i by lia. lia.
  - replace ((i - 1) + 1) with i by lia. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - unfold factorize_loop_state.
    replace ((i - 1) + 1) with i by lia.
    repeat split.
    + lia.
    + lia.
    + lia.
    + lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + apply Forall_app. split; auto.
      constructor; auto. lia.
    + rewrite zprod_app. simpl. subst n'. nia.
    + apply Sorted_snoc; auto.
    + apply Forall_app. split; auto.
      constructor; auto.
    + apply Forall_app. split; auto.
      constructor; auto. lia.
    + apply Forall_app. split. 
      * eapply Forall_impl; [|exact Hfli]. simpl. intros. lia.
      * constructor; [lia | constructor].
    + (* no_small_factor n' i *)
      unfold no_small_factor. intros d Hd.
      intro Habs.
      pose proof rem_zero_div n' d ltac:(lia) ltac:(lia) Habs as [k [Hkeq Hkpos]].
      assert (n = d * (k * i)).
      { rewrite Hneq.
        rewrite Z.mul_comm.
        rewrite Hkeq. ring. }
      assert (Z.rem n d = 0) by (apply (div_rem_zero n d (k*i)); auto; lia).
      unfold no_small_factor in Hnsf.
      apply (Hnsf d); auto.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Proof.
  pre_process.
  unfold factorize_loop_state in H8.
  destruct H8 as [Hn [Hi [Hflen [Hfn0 [Hprod [Hsort [Hzp [Hfli [Hfln Hnsf]]]]]]]]].
  assert (Hii_n : i * i <= n) by (apply quot_lower_bound; lia).
  assert (Hi_lt_n0 : i < n0).
  { destruct (Z_lt_le_dec i n0); auto.
    assert (i >= n0) by lia.
    assert (i * i >= n0 * 2) by nia.
    assert (n0 >= 2) by lia.
    nia. }
  Exists factors_2.
  entailer!.
  - lia.
  - lia.
  - unfold factorize_loop_state.
    repeat split; auto; try lia.
    + eapply Forall_impl; [|exact Hfli]. simpl. intros. lia.
    + unfold no_small_factor. intros d Hd Habs.
      destruct (Z.eq_dec d i).
      * subst d. rewrite H in Habs. discriminate.
      * unfold no_small_factor in Hnsf.
        apply (Hnsf d); auto. lia.
Qed.

Lemma proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Proof.
  pre_process.
  pose proof H8 as Hst.
  unfold factorize_loop_state in H8.
  destruct H8 as [Hn [Hi [Hflen [Hfn0 [Hprod [Hsort [Hzp [Hfli [Hfln Hnsf]]]]]]]]].
  Exists data_2 (factors ++ n :: nil) (Zlength factors + 1).
  entailer!.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - unfold problem_25_spec.
    repeat split.
    + apply Sorted_snoc; auto.
    + rewrite zprod_app. simpl. lia.
    + apply Forall_app. split; auto.
      constructor; auto. 
      apply (zprime_of_loop_exit n0 n i factors); auto.
Qed.
