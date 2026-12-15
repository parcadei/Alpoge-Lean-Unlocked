module
public import P.GenericPointDegreeComparison_M58773
public import P.EquivariantPrimeFamilyBound_M44042
import P.ScaledSpanPowMulMem_M29250
import P.ExistsUniformCardBound_M29154

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.aeval_zero_of_universal_vanishing

private lemma sixth_power_le_window (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma prod_dyadic_indicator_eq {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J PrimeAdicLiftingHypotheses Kv : Type} (y : J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv → F) :
    (∏ κ : Fin (j + 1), if IndexedFunctionCompatibility.PolynomialListBounds a κ n then IntegralFieldRealization y else 1) = IntegralFieldRealization y := by
  obtain ⟨κ, hκ⟩ := IndexedFunctionCompatibility.exists_dyadic_index h
  rcases (show IntegralFieldRealization y = 1 ∨ IntegralFieldRealization y = 0 by unfold IntegralFieldRealization algebraic_independent_of_adjoin_eq_top; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem exists_dyadic_card_bound : ∃ c, ∀ (T W a j k : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card PrimeAdicLiftingHypotheses + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (Num_100 : (modular_matrix_space T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Num_100 S) ∧
      joint_complexity_bound (c * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1))
        (fun x : modular_matrix_space T → Q × J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ Kv) → F =>
          algebraic_independent_of_adjoin_eq_top (Num_100 fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * modular_differential_height x)
        (modular_differential_height (Q := Q') (J := J') (PrimeAdicLiftingHypotheses := Fin j ⊕ PrimeAdicLiftingHypotheses) (Kv := Kv)) := by
  obtain ⟨valuation_det_le_of_span, hb⟩ := IndexedFunctionCompatibility.exists_uniform_card_bound
  refine ⟨128 * (valuation_det_le_of_span + 1) ^ 2, ?_⟩
  intro T W a j k Q J PrimeAdicLiftingHypotheses Kv _ _ _ _ hQ blo_104 ha hW h_le_8599 h_loc_10535 h_le_4924
  rcases isEmpty_or_nonempty (Q × J) with eva_108 | eva_108
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine joint_complexity_bound.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert joint_complexity_bound.comp (T := T) (g := modular_differential_height (Q := Empty) (J := Empty) (PrimeAdicLiftingHypotheses := Fin j ⊕ PrimeAdicLiftingHypotheses) (Kv := Kv))
      (fun (_ : Q × J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv → F) (k : Empty × Empty × IndexedFunctionCompatibility.Equ_100 (Fin j ⊕ PrimeAdicLiftingHypotheses) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [modular_differential_height, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, indicator_true, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => IndexedFunctionCompatibility.integral_realization_eq_one fun i => ?_
    exact (eva_108.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have h_le_3896 : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨eva_108.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at blo_104; omega
    · exact h
  have abv_100 := sixth_power_le_window j
  choose Q₁ J₁ polynomial_size_bound_of_real_parameter h_loc_25182 G Z hQ₁ hJ₁ hG int_109 h_mem_2328 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J PrimeAdicLiftingHypotheses Kv hQ blo_104 ha a0 (hj κ) hW h_le_8599 h_le_4924
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ valuation_det_le_of_span * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (valuation_det_le_of_span * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = valuation_det_le_of_span * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = valuation_det_le_of_span * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    IndexedFunctionCompatibility.exists_bounded_coordinate_family_2 (Q := Q₁ κ) (J := J₁ κ) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) := ⟨(eva_108.some.1, eva_108.some.2, IndexedFunctionCompatibility.arithmeticAction_1)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (valuation_det_le_of_span * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (valuation_det_le_of_span + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (valuation_det_le_of_span + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (valuation_det_le_of_span + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have h_le_6332 : card (IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) ≤ 2 * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by simp; omega
    have h_le_6143 : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ valuation_det_le_of_span ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (valuation_det_le_of_span * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = valuation_det_le_of_span * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ valuation_det_le_of_span * (j + 1) * a * (valuation_det_le_of_span * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = valuation_det_le_of_span ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans abv_100
    let r : (Q × J × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (valuation_det_le_of_span * (j + 1) * 2 ^ j * a) × IndexedFunctionCompatibility.Equ_100 (Fin j ⊕ PrimeAdicLiftingHypotheses) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine IndexedFunctionCompatibility.modular_matrix_card_bound (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, IndexedFunctionCompatibility.arithmeticAction_1))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv)
          ≤ ∑ _κ : Fin (j + 1), valuation_det_le_of_span ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card PrimeAdicLiftingHypotheses + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (h_le_6143 κ) h_le_6332
        _ = 2 * valuation_det_le_of_span ^ 2 * (j + 1) ^ 5 * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by simp; ring
        _ ≤ 2 * valuation_det_le_of_span ^ 2 * (64 * 8 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by gcongr
        _ ≤ 128 * (valuation_det_le_of_span + 1) ^ 2 * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + 1) := by
            rw [show 2 * valuation_det_le_of_span ^ 2 * (64 * 8 ^ j) = 128 * valuation_det_le_of_span ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := differential_height_family_condition.witt_filtration_finset_prod fun κ : Fin (j + 1) => (differential_height_family_condition.reindex_bounded_family (I := Unit) (h_mem_2328 κ)).exists_polynomial_lift_with_support
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IndexedFunctionCompatibility.Equ_100 PrimeAdicLiftingHypotheses Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (valuation_det_le_of_span * (j + 1) ^ 5 * 2 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1))
            = valuation_det_le_of_span * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by ring
          _ ≤ valuation_det_le_of_span * (64 * 8 ^ j) * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (valuation_det_le_of_span + 1) ^ 2 * 8 ^ j * W * a * (card PrimeAdicLiftingHypotheses + card Kv + k + 1) := by
            rw [show valuation_det_le_of_span * (64 * 8 ^ j) = 64 * valuation_det_le_of_span * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prod_indicator_eq_indicator_forall]
        refine indicator_congr ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc modular_differential_height (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), IntegralFieldRealization (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold modular_differential_height
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, IntegralFieldRealization (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, modular_differential_height (Z κ x) := by unfold modular_differential_height; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if IndexedFunctionCompatibility.PolynomialListBounds a κ (wt fun i => x g (q, i, IndexedFunctionCompatibility.arithmeticAction_1)) then IntegralFieldRealization (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => int_109 κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if IndexedFunctionCompatibility.PolynomialListBounds a κ (wt fun i => x g (q, i, IndexedFunctionCompatibility.arithmeticAction_1)) then IntegralFieldRealization (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = modular_differential_height x := by
            unfold modular_differential_height
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prod_dyadic_indicator_eq ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le blo_104)

end
end Ari_102.PolynomialEliminationData
