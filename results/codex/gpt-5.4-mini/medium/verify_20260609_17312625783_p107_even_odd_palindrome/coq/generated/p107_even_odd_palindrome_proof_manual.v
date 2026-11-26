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
From SimpleC.EE.CAV.verify_20260609_17312625783_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  intros x_pre x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Htpos Hpal].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx [fuel [Ht [Hcases [Htbound Hrev]]]]].
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  destruct Hcases as [[Hfuel0 Hr0] | Hcases].
  - 
    clear Hx Ht Htbound Hrev Hfuel0.
    subst r.
    assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
    destruct Hmod as [Hmod_l Hmod_u].
    split; lia.
  - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
    + 
      clear Hx Ht Htbound Hrev Hfuel1.
      assert (Hrbound : 0 <= r <= 9999) by lia.
      assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
      destruct Hmod as [Hmod_l Hmod_u].
      split; lia.
    + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
      * 
        clear Hx Ht Htbound Hrev Hfuel2.
        assert (Hrbound : 0 <= r <= 9999) by lia.
        assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
        destruct Hmod as [Hmod_l Hmod_u].
        split; lia.
      * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
        -- 
           clear Hx Ht Htbound Hrev Hfuel3.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
           destruct Hmod as [Hmod_l Hmod_u].
           split; lia.
        -- 
           clear Hx Ht Htbound Hrev Hfuel4.
           assert (Hrbound : 0 <= r <= 9999) by lia.
           assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
           destruct Hmod as [Hmod_l Hmod_u].
           split; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  subst.
  destruct H1 as [Hx [fuel [Ht [Hcases [Htbound Hrev]]]]].
  unfold pal_reverse_loop_state.
  entailer!.
  all: try lia.
  destruct Hcases as [[Hfuel0 Hr0] | Hcases].
  {
    exists 3%nat.
    subst fuel.
    split.
    {
      split; [apply Z.quot_pos; lia|apply Z.quot_le_upper_bound; lia].
    }
    {
      split.
      {
        assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
        right. left. split; [lia|lia].
      }
      {
        split.
        {
          change (10 ^ Z.of_nat 3) with 1000.
          apply Z.quot_lt_upper_bound; lia.
        }
        {
          assert (Hstep : reverse_digits_loop 3 (t ÷ 10) (r * 10 + t % 10) =
                          reverse_digits_loop 4 t r).
          {
            unfold reverse_digits_loop at 2.
            assert (Htgt : t >? 0 = true) by (apply Z.gtb_gt; lia).
            rewrite Htgt.
            rewrite (Z.rem_mod_nonneg t 10) by lia.
            assert (Htdiv : t ÷ 10 = t / 10)
              by (apply Z.quot_div_nonneg; lia).
            rewrite Htdiv.
            reflexivity.
          }
          rewrite Hstep.
          rewrite Hr0 in Hrev.
          rewrite Hr0.
          exact Hrev.
        }
      }
    }
  }
  {
    destruct Hcases as [[Hfuel1 Hr1] | Hcases].
    {
      exists 2%nat.
      subst fuel.
      split.
      {
        split; [apply Z.quot_pos; lia|apply Z.quot_le_upper_bound; lia].
      }
      {
        split.
        {
          assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
          right. right. left. split; [lia|lia].
        }
        {
          split.
          {
            change (10 ^ Z.of_nat 2) with 100.
            apply Z.quot_lt_upper_bound; lia.
          }
          {
            assert (Hstep : reverse_digits_loop 2 (t ÷ 10) (r * 10 + t % 10) =
                            reverse_digits_loop 3 t r).
            {
              unfold reverse_digits_loop at 2.
              assert (Htgt : t >? 0 = true) by (apply Z.gtb_gt; lia).
              rewrite Htgt.
              rewrite (Z.rem_mod_nonneg t 10) by lia.
              assert (Htdiv : t ÷ 10 = t / 10)
                by (apply Z.quot_div_nonneg; lia).
              rewrite Htdiv.
              reflexivity.
            }
            rewrite Hstep.
            exact Hrev.
          }
        }
      }
    }
    {
      destruct Hcases as [[Hfuel2 Hr2] | Hcases].
      {
        exists 1%nat.
        subst fuel.
        split.
        {
          split; [apply Z.quot_pos; lia|apply Z.quot_le_upper_bound; lia].
        }
        {
          split.
          {
            assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
            right. right. right. left. split; [lia|lia].
          }
          {
            split.
            {
              change (10 ^ Z.of_nat 1) with 10.
              apply Z.quot_lt_upper_bound; lia.
            }
            {
              assert (Hstep : reverse_digits_loop 1 (t ÷ 10) (r * 10 + t % 10) =
                              reverse_digits_loop 2 t r).
              {
                unfold reverse_digits_loop at 2.
                assert (Htgt : t >? 0 = true) by (apply Z.gtb_gt; lia).
                rewrite Htgt.
                rewrite (Z.rem_mod_nonneg t 10) by lia.
                assert (Htdiv : t ÷ 10 = t / 10)
                  by (apply Z.quot_div_nonneg; lia).
                rewrite Htdiv.
                reflexivity.
              }
              rewrite Hstep.
              exact Hrev.
            }
          }
        }
      }
      {
        destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
        {
          exists 0%nat.
          subst fuel.
          split.
          {
            split; [apply Z.quot_pos; lia|apply Z.quot_le_upper_bound; lia].
          }
          {
            split.
            {
              assert (Hmod : 0 <= t % 10 < 10) by (apply Z.rem_bound_pos; lia).
              repeat (eapply or_intror).
              split; [lia|lia].
            }
            {
              split.
              {
                change (10 ^ Z.of_nat 0) with 1.
                apply Z.quot_lt_upper_bound; lia.
              }
              {
                assert (Hstep : reverse_digits_loop 0 (t ÷ 10) (r * 10 + t % 10) =
                                reverse_digits_loop 1 t r).
                {
                  unfold reverse_digits_loop at 2.
                  assert (Htgt : t >? 0 = true) by (apply Z.gtb_gt; lia).
                  rewrite Htgt.
                  rewrite (Z.rem_mod_nonneg t 10) by lia.
                  assert (Htdiv : t ÷ 10 = t / 10)
                    by (apply Z.quot_div_nonneg; lia).
                  rewrite Htdiv.
                  reflexivity.
                }
                rewrite Hstep.
                exact Hrev.
              }
            }
          }
        }
        {
          subst fuel.
          exfalso; lia.
        }
      }
    }
  }
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  intros x_pre x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Htpos Hpal].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx [fuel [Ht [Hcases [Htbound Hrev]]]]].
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  destruct Hcases as [[Hfuel0 Hr0] | Hcases].
  - clear Hx Ht Htbound Hrev Hfuel0.
    subst r.
    split; lia.
  - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
    + clear Hx Ht Htbound Hrev Hfuel1.
      split; lia.
    + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
      * clear Hx Ht Htbound Hrev Hfuel2.
        split; lia.
      * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
        -- clear Hx Ht Htbound Hrev Hfuel3.
           split; lia.
        -- clear Hx Ht Htbound Hrev Hfuel4.
           split; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  subst.
  unfold pal_reverse_loop_state.
  entailer!.
  exists 4%nat.
  split; [lia|].
  split.
  - left. split; [reflexivity|reflexivity].
  - split; [lia|].
    cbv [reverse_digits_loop]. simpl.
    reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  intros x_pre x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Hr [Ht [Hx Hpal]]].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx0 Hpal].
  destruct Hpal as [fuel Hpal].
  destruct Hpal as [Ht0 Hpal].
  destruct Hpal as [Hcases Hpal].
  destruct Hpal as [Htbound Hrev].
  subst x_pre.
  subst r.
  assert (Ht0eq : t = 0) by lia.
  subst t.
  assert (Hrev0 : x0 = reverse_digits_loop 4 x0 0).
  {
    destruct Hcases as [[Hfuel0 Hr0] | Hcases].
    - subst fuel. simpl in Hrev. exact Hrev.
    - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
      + subst fuel. simpl in Hrev. exact Hrev.
      + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
        * subst fuel. simpl in Hrev. exact Hrev.
        * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
          -- subst fuel. simpl in Hrev. exact Hrev.
          -- subst fuel. simpl in Hrev. exact Hrev.
  }
  rewrite Z.leb_gt by lia.
  simpl.
  rewrite Hrev0.
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  intros x_pre x0 t r.
  cbv [SeparationLogic.naive_C_Rules.derivable1
       SeparationLogic.naive_C_Rules.andp
       SeparationLogic.naive_C_Rules.coq_prop
       SeparationLogic.naive_C_Rules.emp].
  simpl.
  intros m Hleft.
  destruct Hleft as [Hpure Hheap].
  clear Hheap.
  destruct Hpure as [Hr [Ht [Hx Hpal]]].
  unfold pal_reverse_loop_state in Hpal.
  destruct Hpal as [Hx0 Hpal].
  destruct Hpal as [fuel Hpal].
  destruct Hpal as [Ht0 Hpal].
  destruct Hpal as [Hcases Hpal].
  destruct Hpal as [Htbound Hrev].
  subst x_pre.
  assert (Ht0eq : t = 0) by lia.
  subst t.
  assert (Hrev0 : r = reverse_digits_loop 4 x0 0).
  {
    destruct Hcases as [[Hfuel0 Hr0] | Hcases].
    - subst fuel. simpl in Hrev. exact Hrev.
    - destruct Hcases as [[Hfuel1 Hr1] | Hcases].
      + subst fuel. simpl in Hrev. exact Hrev.
      + destruct Hcases as [[Hfuel2 Hr2] | Hcases].
        * subst fuel. simpl in Hrev. exact Hrev.
        * destruct Hcases as [[Hfuel3 Hr3] | [Hfuel4 Hr4]].
          -- subst fuel. simpl in Hrev. exact Hrev.
          -- subst fuel. simpl in Hrev. exact Hrev.
  }
  rewrite Z.leb_gt by lia.
  simpl.
  assert (Hneq : reverse_digits_loop 4 x0 0 <> x0).
  {
    intro Heq.
    apply Hr.
    rewrite Hrev0.
    exact Heq.
  }
  apply Z.eqb_neq.
  exact Hneq.
Qed.
