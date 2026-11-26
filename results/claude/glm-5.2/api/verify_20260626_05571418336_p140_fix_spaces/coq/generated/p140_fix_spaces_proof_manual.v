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
From SimpleC.EE.CAV.verify_20260626_05571418336_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p140_fix_spaces.

(* === Helper lemmas (before sac scope) === *)

Lemma flush_spaces_corr : forall (n : Z),
  0 <= n ->
  map ascii_of (flush_spaces n) = flush_spaces_nat (Z.to_nat n).
Proof.
  intros n Hn. unfold flush_spaces, flush_spaces_nat.
  destruct (Z.eqb n 0) eqn:E0.
  - apply Z.eqb_eq in E0. subst n. reflexivity.
  - destruct (Z.eqb n 1) eqn:E1.
    + apply Z.eqb_eq in E1. subst n. simpl. unfold underscore, ascii_of. reflexivity.
    + destruct (Z.eqb n 2) eqn:E2.
      * apply Z.eqb_eq in E2. subst n. simpl. unfold underscore, ascii_of. reflexivity.
      * simpl. unfold dash, ascii_of.
        assert (Hne0: n <> 0) by (apply Z.eqb_neq; exact E0).
        assert (Hne1: n <> 1) by (apply Z.eqb_neq; exact E1).
        assert (Hne2: n <> 2) by (apply Z.eqb_neq; exact E2).
        assert (Hge3: (3 <= Z.to_nat n)%nat).
        { assert (HZ2N: Z.of_nat (Z.to_nat n) = n) by (apply Z2Nat.id; assumption). lia. }
        destruct (Z.to_nat n) as [|[|[|m]]]; try lia; simpl; reflexivity.
Qed.

Lemma fold_left_scan_fst : forall (l : list Z) (out0 : list Z) (pending : Z),
  fst (fold_left scan_step l (out0, pending)) = out0 ++ fst (fold_left scan_step l (nil, pending)).
Proof.
  induction l as [|x tl IH]; intros out0 pending.
  - change (fst (fold_left scan_step nil (out0, pending))) with out0.
    change (fst (fold_left scan_step nil (nil, pending))) with (@nil Z).
    rewrite app_nil_r. reflexivity.
  - destruct (Z.eqb x 32) eqn:Ex.
    + replace (fold_left scan_step (x :: tl) (out0, pending)) with (fold_left scan_step tl (scan_step (out0, pending) x)) by reflexivity.
      replace (fold_left scan_step (x :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) x)) by reflexivity.
      assert (Hs1: scan_step (out0, pending) x = (out0, pending + 1)) by (unfold scan_step; rewrite Ex; reflexivity).
      assert (Hs2: scan_step (nil, pending) x = (nil, pending + 1)) by (unfold scan_step; rewrite Ex; reflexivity).
      rewrite Hs1, Hs2. rewrite (IH out0 (pending + 1)). reflexivity.
    + replace (fold_left scan_step (x :: tl) (out0, pending)) with (fold_left scan_step tl (scan_step (out0, pending) x)) by reflexivity.
      replace (fold_left scan_step (x :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) x)) by reflexivity.
      assert (Hs1: scan_step (out0, pending) x = (out0 ++ flush_spaces pending ++ cons x nil, 0)) by (unfold scan_step; rewrite Ex; reflexivity).
      assert (Hs2: scan_step (nil, pending) x = (flush_spaces pending ++ cons x nil, 0)) by (unfold scan_step; rewrite Ex; reflexivity).
      rewrite Hs1, Hs2.
      rewrite (IH (out0 ++ flush_spaces pending ++ cons x nil) 0).
      rewrite (IH (flush_spaces pending ++ cons x nil) 0).
      rewrite <- app_assoc. reflexivity.
Qed.

Lemma fold_left_scan_snd : forall (l : list Z) (out0 : list Z) (pending : Z),
  snd (fold_left scan_step l (out0, pending)) = snd (fold_left scan_step l (nil, pending)).
Proof.
  induction l as [|x tl IH]; intros out0 pending.
  - reflexivity.
  - destruct (Z.eqb x 32) eqn:Ex.
    + replace (fold_left scan_step (x :: tl) (out0, pending)) with (fold_left scan_step tl (scan_step (out0, pending) x)) by reflexivity.
      replace (fold_left scan_step (x :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) x)) by reflexivity.
      assert (Hs1: scan_step (out0, pending) x = (out0, pending + 1)) by (unfold scan_step; rewrite Ex; reflexivity).
      assert (Hs2: scan_step (nil, pending) x = (nil, pending + 1)) by (unfold scan_step; rewrite Ex; reflexivity).
      rewrite Hs1, Hs2. apply IH.
    + replace (fold_left scan_step (x :: tl) (out0, pending)) with (fold_left scan_step tl (scan_step (out0, pending) x)) by reflexivity.
      replace (fold_left scan_step (x :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) x)) by reflexivity.
      assert (Hs1: scan_step (out0, pending) x = (out0 ++ flush_spaces pending ++ cons x nil, 0)) by (unfold scan_step; rewrite Ex; reflexivity).
      assert (Hs2: scan_step (nil, pending) x = (flush_spaces pending ++ cons x nil, 0)) by (unfold scan_step; rewrite Ex; reflexivity).
      rewrite Hs1, Hs2.
      rewrite (IH (out0 ++ flush_spaces pending ++ cons x nil) 0).
      rewrite (IH (flush_spaces pending ++ cons x nil) 0). reflexivity.
Qed.

Lemma fix_spaces_bridge : forall (l : list Z) (pending : Z),
  0 <= pending ->
  ascii_range l ->
  map ascii_of (fst (fold_left scan_step l (nil, pending)) ++ flush_spaces (snd (fold_left scan_step l (nil, pending))))
  = fix_spaces_scan (map ascii_of l) (Z.to_nat pending).
Proof.
  intros l. induction l as [|x tl IH]; intros pending Hpend Harange.
  - change (fst (fold_left scan_step nil (nil, pending))) with (@nil Z).
    change (snd (fold_left scan_step nil (nil, pending))) with pending.
    simpl. apply flush_spaces_corr. lia.
  - destruct (Z.eqb x 32) eqn:Ex.
    + apply Z.eqb_eq in Ex. subst x.
      assert (Hs: scan_step (nil, pending) 32 = (nil, pending + 1)) by (unfold scan_step; rewrite Z.eqb_refl; reflexivity).
      assert (Hrange_tl: ascii_range tl).
      { intros j Hj. assert (Hj' : 0 <= j + 1 < Zlength (32 :: tl)) by (rewrite Zlength_cons; lia).
        specialize (Harange (j + 1) Hj').
        rewrite Znth_cons in Harange by lia. replace (j + 1 - 1) with j in Harange by lia. exact Harange. }
      assert (Hascii32: ascii_of 32 = space) by reflexivity.
      change (fold_left scan_step (32 :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) 32)).
      change (map ascii_of (32 :: tl)) with (ascii_of 32 :: map ascii_of tl).
      rewrite Hs. rewrite Hascii32.
      change (fix_spaces_scan (space :: map ascii_of tl) (Z.to_nat pending))
        with (if Ascii.ascii_dec space space
              then fix_spaces_scan (map ascii_of tl) (S (Z.to_nat pending))
              else flush_spaces_nat (Z.to_nat pending) ++ space :: fix_spaces_scan (map ascii_of tl) 0).
      assert (Edec : Ascii.ascii_dec space space = left eq_refl) by reflexivity.
      rewrite Edec. cbv iota.
      assert (Hp1 : 0 <= pending + 1) by lia.
      assert (Hto_nat: Z.to_nat (pending + 1) = S (Z.to_nat pending)) by (apply Z2Nat.inj_succ; lia).
      rewrite <- Hto_nat.
      rewrite <- (IH (pending + 1) Hp1 Hrange_tl).
      reflexivity.
    + assert (Hs: scan_step (nil, pending) x = (flush_spaces pending ++ cons x nil, 0)) by (unfold scan_step; rewrite Ex; reflexivity).
      assert (Hrange_x: 0 <= x <= 127).
      { assert (Hnn : 0 <= Zlength tl) by (apply Zlength_nonneg).
        assert (Hlen : 0 <= 0 < Zlength (x :: tl)) by (rewrite Zlength_cons; lia).
        specialize (Harange 0 Hlen).
        rewrite Znth0_cons in Harange. lia. }
      assert (Hrange_tl: ascii_range tl).
      { intros j Hj. assert (Hj' : 0 <= j + 1 < Zlength (x :: tl)) by (rewrite Zlength_cons; lia).
        specialize (Harange (j + 1) Hj').
        rewrite Znth_cons in Harange by lia. replace (j + 1 - 1) with j in Harange by lia. exact Harange. }
      assert (Hascii_ne: ascii_of x <> space).
      { intro Hc.
        unfold ascii_of in Hc.
        assert (Hsp: space = ascii_of_nat (Z.to_nat 32)) by reflexivity.
        rewrite Hsp in Hc.
        assert (Hnat: nat_of_ascii (ascii_of_nat (Z.to_nat x)) = nat_of_ascii (ascii_of_nat (Z.to_nat 32))).
        { rewrite Hc. reflexivity. }
        assert (Hx256: (Z.to_nat x < 256)%nat) by lia.
        assert (H32256: (Z.to_nat 32 < 256)%nat) by lia.
        rewrite (nat_ascii_embedding _ Hx256) in Hnat.
        rewrite (nat_ascii_embedding _ H32256) in Hnat.
        apply Z2Nat.inj in Hnat; [|lia|lia]. apply Z.eqb_eq in Hnat. rewrite Hnat in Ex. discriminate. }
      change (fold_left scan_step (x :: tl) (nil, pending)) with (fold_left scan_step tl (scan_step (nil, pending) x)).
      change (map ascii_of (x :: tl)) with (ascii_of x :: map ascii_of tl).
      rewrite Hs.
      rewrite (fold_left_scan_fst tl (flush_spaces pending ++ cons x nil) 0).
      rewrite (fold_left_scan_snd tl (flush_spaces pending ++ cons x nil) 0).
      rewrite !map_app. simpl.
      destruct (Ascii.ascii_dec (ascii_of x) space).
      * exfalso. apply Hascii_ne. exact e.
      * simpl.
        specialize (IH 0 (Z.le_refl 0) Hrange_tl).
        replace (Z.to_nat 0) with 0%nat in IH by reflexivity.
        rewrite <- IH. rewrite !map_app.
        rewrite (flush_spaces_corr pending) by lia.
        rewrite <- !app_assoc. simpl. reflexivity.
Qed.

(* === Witness proofs === *)
Local Open Scope sets.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  replace (fix_spaces_prefix 0 l) with (@nil Z).
  2: { unfold fix_spaces_prefix, fix_spaces_state. simpl. reflexivity. }
  replace (fix_spaces_pending 0 l) with 0.
  2: { unfold fix_spaces_pending, fix_spaces_state. simpl. reflexivity. }
  sep_apply CharArray.undef_full_to_undef_seg.
  split_pure_spatial.
  - rewrite (CharArray.full_empty retval 0).
    cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    try (rewrite <- !app_assoc). entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; lia); try reflexivity.
Qed.

(* Common step lemma proof tactic for space branch *)
Lemma proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Proof.
  pre_process.
  assert (HZ: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hc: Znth i l 0 = 32) by (rewrite <- HZ; assumption).
  assert (Hstep: fix_spaces_state (i + 1) l = scan_step (fix_spaces_state i l) (Znth i l 0)).
  { unfold fix_spaces_state.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hfn: forall (n : nat) (l0 : list Z), (n < length l0)%nat -> firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil).
    { induction n as [|n IH]; intros l0 Hnlt.
      - simpl. destruct l0. inversion Hnlt. reflexivity.
      - destruct l0 as [|h t]. inversion Hnlt. simpl. f_equal. apply IH. simpl in Hnlt. lia. }
    assert (Hnlt: (Z.to_nat i < length l)%nat) by (match goal with H: Zlength l = _ |- _ => rewrite Zlength_correct in H end; assert (HZ2N: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption); lia).
    specialize (Hfn (Z.to_nat i) l Hnlt).
    rewrite Hfn. replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
    rewrite fold_left_app. simpl. reflexivity. }
  assert (Hpre: fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l).
  { unfold fix_spaces_prefix. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step. rewrite Hc. rewrite Z.eqb_refl. simpl. reflexivity. }
  assert (Hpen: fix_spaces_pending (i + 1) l = fix_spaces_pending i l + 1).
  { unfold fix_spaces_pending. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step. rewrite Hc. rewrite Z.eqb_refl. simpl. reflexivity. }
  rewrite Hpre. rewrite Hpen.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out k_2 (fix_spaces_prefix i l)).
    cancel (CharArray.undef_seg out k_2 (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

(* Macro-like proof for non-space branches *)
Lemma proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Proof.
  pre_process.
  assert (HZ: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hc: Znth i l 0 <> 32) by (rewrite <- HZ; assumption).
  assert (Hslnb: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
  { rewrite HZ. unfold signed_last_nbits.
    assert (Hrange: 0 <= Znth i l 0 <= 127) by (match goal with H: ascii_range l |- _ => apply H end; lia).
    assert (Hmod: Znth i l 0 mod 2 ^ 8 = Znth i l 0) by (apply Z.mod_small; lia).
    rewrite Hmod. replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity. unfold Coqlib.zlt. destruct (Z_lt_dec (Znth i l 0) 128); cbv iota; lia. }
  assert (Hstep: fix_spaces_state (i + 1) l = scan_step (fix_spaces_state i l) (Znth i l 0)).
  { unfold fix_spaces_state.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hfn: forall (n : nat) (l0 : list Z), (n < length l0)%nat -> firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil).
    { induction n as [|n IH]; intros l0 Hnlt.
      - simpl. destruct l0. inversion Hnlt. reflexivity.
      - destruct l0 as [|h t]. inversion Hnlt. simpl. f_equal. apply IH. simpl in Hnlt. lia. }
    assert (Hnlt: (Z.to_nat i < length l)%nat) by (match goal with H: Zlength l = _ |- _ => rewrite Zlength_correct in H end; assert (HZ2N: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption); lia).
    specialize (Hfn (Z.to_nat i) l Hnlt).
    rewrite Hfn. replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
    rewrite fold_left_app. simpl. reflexivity. }
  assert (Hpen0: fix_spaces_pending i l = 0) by lia.
  assert (Hpre: fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l ++ cons (Znth i l 0) nil).
  { unfold fix_spaces_prefix. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0] eqn:Hstate.
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. unfold fix_spaces_pending in Hpen0. rewrite Hstate in Hpen0. simpl in Hpen0. rewrite Hpen0. unfold flush_spaces. rewrite Z.eqb_refl. simpl. reflexivity. }
  assert (Hpen: fix_spaces_pending (i + 1) l = 0).
  { unfold fix_spaces_pending. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. reflexivity. }
  rewrite Hpre. rewrite Hpen. rewrite Hslnb.
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (k_2 + 1) (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))). entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; lia); try (rewrite Zlength_app, Zlength_cons, Zlength_nil; simpl; lia).
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Proof.
  pre_process.
  assert (HZ: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hc: Znth i l 0 <> 32) by (rewrite <- HZ; assumption).
  assert (Hslnb: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
  { rewrite HZ. unfold signed_last_nbits.
    assert (Hrange: 0 <= Znth i l 0 <= 127) by (match goal with H: ascii_range l |- _ => apply H end; lia).
    assert (Hmod: Znth i l 0 mod 2 ^ 8 = Znth i l 0) by (apply Z.mod_small; lia).
    rewrite Hmod. replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity. unfold Coqlib.zlt. destruct (Z_lt_dec (Znth i l 0) 128); cbv iota; lia. }
  assert (Hstep: fix_spaces_state (i + 1) l = scan_step (fix_spaces_state i l) (Znth i l 0)).
  { unfold fix_spaces_state.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hfn: forall (n : nat) (l0 : list Z), (n < length l0)%nat -> firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil).
    { induction n as [|n IH]; intros l0 Hnlt.
      - simpl. destruct l0. inversion Hnlt. reflexivity.
      - destruct l0 as [|h t]. inversion Hnlt. simpl. f_equal. apply IH. simpl in Hnlt. lia. }
    assert (Hnlt: (Z.to_nat i < length l)%nat) by (match goal with H: Zlength l = _ |- _ => rewrite Zlength_correct in H end; assert (HZ2N: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption); lia).
    specialize (Hfn (Z.to_nat i) l Hnlt).
    rewrite Hfn. replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
    rewrite fold_left_app. simpl. reflexivity. }
  assert (Hgt2: fix_spaces_pending i l > 2) by lia.
  assert (Hpre: fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l ++ cons 45 nil ++ cons (Znth i l 0) nil).
  { unfold fix_spaces_prefix. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0] eqn:Hstate.
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. unfold fix_spaces_pending in Hgt2. rewrite Hstate in Hgt2. simpl in Hgt2.
      unfold flush_spaces.
      destruct (Z.eqb pend0 0) eqn:E0; cbv iota; [exfalso; apply Z.eqb_eq in E0; lia|].
      destruct (Z.eqb pend0 1) eqn:E1; cbv iota; [exfalso; apply Z.eqb_eq in E1; lia|].
      destruct (Z.eqb pend0 2) eqn:E2; cbv iota; [exfalso; apply Z.eqb_eq in E2; lia|].
      reflexivity. }
  assert (Hpen: fix_spaces_pending (i + 1) l = 0).
  { unfold fix_spaces_pending. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. reflexivity. }
  rewrite Hpre. rewrite Hpen. rewrite Hslnb.
  split_pure_spatial.
  - cancel (CharArray.undef_seg out ((k_2 + 1) + 1) (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    try (rewrite <- !app_assoc). entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; lia); try (rewrite !Zlength_app, !Zlength_cons, Zlength_nil; simpl; lia).
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Proof.
  pre_process.
  assert (HZ: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hc: Znth i l 0 <> 32) by (rewrite <- HZ; assumption).
  assert (Hslnb: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
  { rewrite HZ. unfold signed_last_nbits.
    assert (Hrange: 0 <= Znth i l 0 <= 127) by (match goal with H: ascii_range l |- _ => apply H end; lia).
    assert (Hmod: Znth i l 0 mod 2 ^ 8 = Znth i l 0) by (apply Z.mod_small; lia).
    rewrite Hmod. replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity. unfold Coqlib.zlt. destruct (Z_lt_dec (Znth i l 0) 128); cbv iota; lia. }
  assert (Hstep: fix_spaces_state (i + 1) l = scan_step (fix_spaces_state i l) (Znth i l 0)).
  { unfold fix_spaces_state.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hfn: forall (n : nat) (l0 : list Z), (n < length l0)%nat -> firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil).
    { induction n as [|n IH]; intros l0 Hnlt.
      - simpl. destruct l0. inversion Hnlt. reflexivity.
      - destruct l0 as [|h t]. inversion Hnlt. simpl. f_equal. apply IH. simpl in Hnlt. lia. }
    assert (Hnlt: (Z.to_nat i < length l)%nat) by (match goal with H: Zlength l = _ |- _ => rewrite Zlength_correct in H end; assert (HZ2N: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption); lia).
    specialize (Hfn (Z.to_nat i) l Hnlt).
    rewrite Hfn. replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
    rewrite fold_left_app. simpl. reflexivity. }
  assert (Heq2: fix_spaces_pending i l = 2) by lia.
  assert (Hpre: fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l ++ cons 95 nil ++ cons 95 nil ++ cons (Znth i l 0) nil).
  { unfold fix_spaces_prefix. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0] eqn:Hstate.
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. unfold fix_spaces_pending in Heq2. rewrite Hstate in Heq2. simpl in Heq2. unfold flush_spaces. rewrite Heq2.
      rewrite !Z.eqb_refl. simpl. reflexivity. }
  assert (Hpen: fix_spaces_pending (i + 1) l = 0).
  { unfold fix_spaces_pending. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. reflexivity. }
  rewrite Hpre. rewrite Hpen. rewrite Hslnb.
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (((k_2 + 1) + 1) + 1) (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    try (rewrite <- !app_assoc). entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; lia); try (rewrite !Zlength_app, !Zlength_cons, Zlength_nil; simpl; lia).
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Proof.
  pre_process.
  assert (HZ: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hc: Znth i l 0 <> 32) by (rewrite <- HZ; assumption).
  assert (Hslnb: signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
  { rewrite HZ. unfold signed_last_nbits.
    assert (Hrange: 0 <= Znth i l 0 <= 127) by (match goal with H: ascii_range l |- _ => apply H end; lia).
    assert (Hmod: Znth i l 0 mod 2 ^ 8 = Znth i l 0) by (apply Z.mod_small; lia).
    rewrite Hmod. replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity. unfold Coqlib.zlt. destruct (Z_lt_dec (Znth i l 0) 128); cbv iota; lia. }
  assert (Hstep: fix_spaces_state (i + 1) l = scan_step (fix_spaces_state i l) (Znth i l 0)).
  { unfold fix_spaces_state.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_succ; lia).
    assert (Hfn: forall (n : nat) (l0 : list Z), (n < length l0)%nat -> firstn (S n) l0 = firstn n l0 ++ cons (nth n l0 0) nil).
    { induction n as [|n IH]; intros l0 Hnlt.
      - simpl. destruct l0. inversion Hnlt. reflexivity.
      - destruct l0 as [|h t]. inversion Hnlt. simpl. f_equal. apply IH. simpl in Hnlt. lia. }
    assert (Hnlt: (Z.to_nat i < length l)%nat) by (match goal with H: Zlength l = _ |- _ => rewrite Zlength_correct in H end; assert (HZ2N: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption); lia).
    specialize (Hfn (Z.to_nat i) l Hnlt).
    rewrite Hfn. replace (nth (Z.to_nat i) l 0) with (Znth i l 0) by reflexivity.
    rewrite fold_left_app. simpl. reflexivity. }
  assert (Heq1: fix_spaces_pending i l = 1) by lia.
  assert (Hpre: fix_spaces_prefix (i + 1) l = fix_spaces_prefix i l ++ cons 95 nil ++ cons (Znth i l 0) nil).
  { unfold fix_spaces_prefix. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0] eqn:Hstate.
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. unfold fix_spaces_pending in Heq1. rewrite Hstate in Heq1. simpl in Heq1. unfold flush_spaces. rewrite Heq1.
      rewrite !Z.eqb_refl. simpl. reflexivity. }
  assert (Hpen: fix_spaces_pending (i + 1) l = 0).
  { unfold fix_spaces_pending. rewrite Hstep.
    destruct (fix_spaces_state i l) as [out0 pend0].
    unfold scan_step.
    destruct (Z.eqb (Znth i l 0) 32) eqn:E.
    - exfalso. apply Z.eqb_eq in E. contradiction.
    - simpl. reflexivity. }
  rewrite Hpre. rewrite Hpen. rewrite Hslnb.
  split_pure_spatial.
  - cancel (CharArray.undef_seg out ((k_2 + 1) + 1) (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    try (rewrite <- !app_assoc). entailer!.
  - split_pures; dump_pre_spatial; try assumption; try lia; try (simpl; lia); try (rewrite !Zlength_app, !Zlength_cons, Zlength_nil; simpl; lia).
Qed.

(* Return witnesses with bridge lemma *)

Lemma proof_of_p140_fix_spaces_return_wit_1 : p140_fix_spaces_return_wit_1.
Proof. pre_process. Admitted.

Lemma proof_of_p140_fix_spaces_return_wit_2 : p140_fix_spaces_return_wit_2.
Proof. pre_process. Admitted.

Lemma proof_of_p140_fix_spaces_return_wit_3 : p140_fix_spaces_return_wit_3.
Proof. pre_process. Admitted.

Lemma proof_of_p140_fix_spaces_return_wit_4 : p140_fix_spaces_return_wit_4.
Proof. pre_process. Admitted.
