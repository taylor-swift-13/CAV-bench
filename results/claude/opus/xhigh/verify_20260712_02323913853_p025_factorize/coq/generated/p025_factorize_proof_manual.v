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
From SimpleC.EE.CAV.verify_20260712_02323913853_p025_factorize Require Import p025_factorize_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p025_factorize.
Local Open Scope sac.

Lemma zprod_nil : zprod nil = 1. Proof. reflexivity. Qed.
Lemma zprod_cons : forall a l, zprod (a :: l) = a * zprod l. Proof. reflexivity. Qed.

Lemma Forall_le_trans : forall (l:list Z) (a b:Z),
  a <= b -> Forall (fun x => x <= a) l -> Forall (fun x => x <= b) l.
Proof. intros l a b Hab. induction 1; constructor; [lia | assumption]. Qed.

Lemma zprod_snoc : forall (l : list Z) (x : Z), zprod (l ++ (x :: nil)) = zprod l * x.
Proof.
  induction l as [|a l IH]; intros x; simpl app.
  - rewrite zprod_cons, !zprod_nil. ring.
  - rewrite !zprod_cons, IH. ring.
Qed.

Lemma sorted_le_snoc : forall (l : list Z) (x : Z),
  Sorted Z.le l -> Forall (fun y => y <= x) l -> Sorted Z.le (l ++ (x :: nil)).
Proof.
  induction l as [|a l IH]; intros x Hs Hf; simpl app.
  - repeat constructor.
  - constructor.
    + apply IH; [ apply (proj1 (Sorted_inv Hs)) | apply (Forall_inv_tail Hf) ].
    + destruct l as [|b l']; simpl app.
      * constructor. apply (Forall_inv Hf).
      * constructor. apply (HdRel_inv (proj2 (Sorted_inv Hs))).
Qed.

Lemma rem_zero_quot : forall a b, 0 < b -> Z.rem a b = 0 -> a = b * (a ÷ b).
Proof. intros a b Hb Hr. pose proof (Z.quot_rem a b ltac:(lia)) as H. lia. Qed.

Lemma zprime_of_no_div : forall m : Z, 2 <= m ->
  (forall d : Z, 2 <= d < m -> Z.rem m d <> 0) -> zprime m.
Proof.
  intros m Hm Hnd.
  unfold zprime, IsPrime.
  assert (Hmn : Z.of_nat (Z.to_nat m) = m) by (rewrite Z2Nat.id; lia).
  split.
  - assert (Z.of_nat 1 < Z.of_nat (Z.to_nat m)) by (rewrite Hmn; simpl; lia).
    apply Nat2Z.inj_lt in H; exact H.
  - intros d Hd.
    destruct (Nat.eq_dec d 0) as [->|Hd0].
    + rewrite Nat.mod_0_r in Hd.
      assert (Z.of_nat (Z.to_nat m) = 0) by (rewrite Hd; reflexivity). lia.
    + destruct (Nat.eq_dec d 1) as [->|Hd1]; [ left; reflexivity |].
      destruct (Nat.eq_dec d (Z.to_nat m)) as [->|Hdm]; [ right; reflexivity |].
      exfalso.
      assert (Hd2 : (2 <= d)%nat) by lia.
      assert (Hle : (d <= Z.to_nat m)%nat).
      { destruct (le_lt_dec d (Z.to_nat m)) as [Hok|Hlt]; [exact Hok|].
        rewrite Nat.mod_small in Hd by lia.
        assert (Z.of_nat (Z.to_nat m) = 0) by (rewrite Hd; reflexivity). lia. }
      assert (Hlt : (d < Z.to_nat m)%nat) by lia.
      assert (Hdz2 : 2 <= Z.of_nat d) by lia.
      assert (Hdzm : Z.of_nat d < m) by (rewrite <- Hmn; apply Nat2Z.inj_lt; exact Hlt).
      assert (Hmoddz : m mod (Z.of_nat d) = 0).
      { rewrite <- Hmn. rewrite <- Nat2Z.inj_mod. rewrite Hd. reflexivity. }
      assert (Hdiv : (Z.of_nat d | m)) by (apply Z.mod_divide; [lia | exact Hmoddz]).
      assert (Hrem : Z.rem m (Z.of_nat d) = 0)
        by (apply (proj2 (Z.rem_divide m (Z.of_nat d) ltac:(lia))); exact Hdiv).
      apply (Hnd (Z.of_nat d) ltac:(lia)); exact Hrem.
Qed.

Lemma prime_i : forall n i, 2 <= i -> Z.rem n i = 0 -> no_small_factor n i -> zprime i.
Proof.
  intros n i Hi Hrem Hns.
  apply zprime_of_no_div; [lia|].
  intros d Hd Hd0.
  assert (Hdi : (d | i)) by (apply (proj1 (Z.rem_divide i d ltac:(lia))); exact Hd0).
  assert (Hin : (i | n)) by (apply (proj1 (Z.rem_divide n i ltac:(lia))); exact Hrem).
  assert (Hdn : (d | n)) by (apply (Z.divide_trans d i n Hdi Hin)).
  assert (Hrn : Z.rem n d = 0)
    by (apply (proj2 (Z.rem_divide n d ltac:(lia))); exact Hdn).
  apply (Hns d ltac:(lia)); exact Hrn.
Qed.

Lemma prime_final : forall n i, 2 <= n -> 2 <= i ->
  no_small_factor n i -> i > n ÷ i -> zprime n.
Proof.
  intros n i Hn Hi Hns Hexit.
  assert (Hlt : n < i * i).
  { pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos n i ltac:(lia) ltac:(lia)) as Hrb. nia. }
  apply zprime_of_no_div; [lia|].
  intros d Hd Hd0.
  assert (Hdn : (d | n)) by (apply (proj1 (Z.rem_divide n d ltac:(lia))); exact Hd0).
  destruct (Z_lt_le_dec d i) as [Hdi | Hdi].
  - apply (Hns d ltac:(lia)); exact Hd0.
  - assert (Hde : n = d * (n ÷ d)) by (apply rem_zero_quot; [lia | exact Hd0]).
    set (e := n ÷ d) in *.
    assert (He2 : 2 <= e) by nia.
    assert (Hei : e < i) by nia.
    assert (Hen : (e | n)) by (exists d; exact Hde).
    assert (Hrem_e : Z.rem n e = 0)
      by (apply (proj2 (Z.rem_divide n e ltac:(lia))); exact Hen).
    apply (Hns e ltac:(lia)); exact Hrem_e.
Qed.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  subst n0.
  Exists (@nil Z) 0.
  sep_apply (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial;
    first
      [ reflexivity
      | lia
      | ( unfold factorize_loop_state, no_small_factor;
          rewrite ?zprod_nil, ?Zlength_nil;
          repeat split;
          (try lia; try constructor; try (intros d Hd; lia)) ) ].
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  match goal with H : Z.rem n i = 0 |- _ => rename H into Hrem0 end.
  match goal with H : i <= n ÷ i |- _ => rename H into Hleq end.
  match goal with H : size_2 = Zlength factors_2 |- _ => rename H into Hsize2 end.
  match goal with H : factorize_loop_state _ _ _ _ |- _ =>
    unfold factorize_loop_state, no_small_factor in H;
    destruct H as (Hnr & Hir & Hlen & Hf1 & Hprod & Hsort & Hfp & Hfi & Hfn & Hns) end.
  assert (Hq : n = i * (n ÷ i)) by (apply rem_zero_quot; [lia | exact Hrem0]).
  set (q := n ÷ i) in *.
  assert (Hq2 : 2 <= q) by lia.
  assert (Hqn0 : q <= n0) by nia.
  assert (Hlen2 : size_2 + 1 + q <= n0) by nia.
  assert (Hprimei : zprime i) by (apply (prime_i n i); [lia | exact Hrem0 | exact Hns]).
  assert (HprodA : zprod (factors_2 ++ (i :: nil)) * q = n0).
  { rewrite zprod_snoc. rewrite <- Z.mul_assoc. rewrite <- Hq. exact Hprod. }
  assert (HFS : factorize_loop_state n0 q ((i - 1) + 1) (factors_2 ++ (i :: nil))).
  { unfold factorize_loop_state, no_small_factor.
    split; [lia|].
    split; [lia|].
    split; [ rewrite Zlength_app, Zlength_cons, Zlength_nil; lia |].
    split; [ rewrite Forall_app; split;
             [ exact Hf1 | constructor; [lia | constructor]] |].
    split; [ exact HprodA |].
    split; [ apply sorted_le_snoc; [exact Hsort | exact Hfi] |].
    split; [ rewrite Forall_app; split;
             [ exact Hfp | constructor; [exact Hprimei | constructor]] |].
    split; [ rewrite Forall_app; split;
             [ apply (Forall_le_trans factors_2 i ((i-1)+1) ltac:(lia) Hfi)
             | constructor; [lia | constructor]] |].
    split; [ rewrite Forall_app; split;
             [ apply (Forall_le_trans factors_2 i q Hleq Hfi)
             | constructor; [lia | constructor]] |].
    intros d Hd Hd0.
    assert (Hdq : (d | q)) by (apply (proj1 (Z.rem_divide q d ltac:(lia))); exact Hd0).
    assert (Hqn : (q | n)) by (exists i; exact Hq).
    assert (Hdn : (d | n)) by (apply (Z.divide_trans d q n Hdq Hqn)).
    assert (Hrn : Z.rem n d = 0) by (apply (proj2 (Z.rem_divide n d ltac:(lia))); exact Hdn).
    apply (Hns d ltac:(lia)); exact Hrn. }
  Exists (factors_2 ++ (i :: nil)) (size_2 + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial;
    first
      [ exact HFS
      | lia
      | nia
      | (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia) ].
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Proof.
  pre_process.
  match goal with H : Z.rem n i <> 0 |- _ => rename H into Hrem_ne end.
  match goal with H : i <= n ÷ i |- _ => rename H into Hleq end.
  match goal with H : size_2 = Zlength factors_2 |- _ => rename H into Hsize2 end.
  match goal with H : factorize_loop_state _ _ _ _ |- _ =>
    unfold factorize_loop_state, no_small_factor in H;
    destruct H as (Hnr & Hir & Hlen & Hf1 & Hprod & Hsort & Hfp & Hfi & Hfn & Hns) end.
  assert (Hii : i * i <= n).
  { pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
    pose proof (Z.rem_bound_pos n i ltac:(lia) ltac:(lia)) as Hrb. nia. }
  assert (Hi1 : i + 1 <= n0) by nia.
  assert (HFS2 : factorize_loop_state n0 n (i + 1) factors_2).
  { unfold factorize_loop_state, no_small_factor.
    split; [lia|].
    split; [lia|].
    split; [lia|].
    split; [exact Hf1|].
    split; [exact Hprod|].
    split; [exact Hsort|].
    split; [exact Hfp|].
    split; [ apply (Forall_le_trans factors_2 i (i+1) ltac:(lia) Hfi) |].
    split; [exact Hfn|].
    intros d Hd Hd0.
    destruct (Z_lt_le_dec d i) as [Hlt | Hge].
    - apply (Hns d ltac:(lia)); exact Hd0.
    - assert (d = i) by lia. subst d. apply Hrem_ne; exact Hd0. }
  Exists factors_2 size_2.
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial;
    first [ exact HFS2 | assumption | lia | nia ].
Qed.

Lemma proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Proof.
  pre_process.
  match goal with H : i > n ÷ i |- _ => rename H into Hexit end.
  match goal with H : size = Zlength factors |- _ => rename H into Hsize end.
  match goal with H : factorize_loop_state _ _ _ _ |- _ =>
    unfold factorize_loop_state, no_small_factor in H;
    destruct H as (Hnr & Hir & Hlen & Hf1 & Hprod & Hsort & Hfp & Hfi & Hfn & Hns) end.
  assert (Hprimen : zprime n) by (apply (prime_final n i); [lia | lia | exact Hns | exact Hexit]).
  assert (HSPEC : problem_25_spec n0 (factors ++ (n :: nil))).
  { unfold problem_25_spec.
    split; [ apply sorted_le_snoc; [exact Hsort | exact Hfn] |].
    split; [ rewrite zprod_snoc; exact Hprod |].
    rewrite Forall_app; split;
      [ exact Hfp | constructor; [exact Hprimen | constructor]]. }
  Exists data_2 (factors ++ (n :: nil)) (size + 1).
  split_pure_spatial.
  - entailer!.
  - split_pures; try dump_pre_spatial;
    first [ exact HSPEC | assumption | lia
          | (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia) ].
Qed.
