import P.SubmoduleLimitModel_M79422

noncomputable section
namespace w_arith.EffectiveForm_1.IdealGenerators_1
open IntermediateFieldIndependence_2
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem valuation_eq_exp_neg_order (P : Place_1 k K) : P.valuation_pow_degree_le_of_total_degree_le (0 : K) = 0 := by
  have h0 : (0 : K) ∈ P.R := P.R.zero_mem
  have hS : ¬ BddAbove {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := by
    rintro ⟨b, hb⟩
    have hm : b + 1 ∈ {n : ℕ | ∃ h : (0 : K) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} := ⟨h0, Ideal.zero_mem _⟩
    have := hb hm
    omega
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le Place_1.valuation_index
  rw [if_pos h0, Nat.sSup_of_not_bddAbove hS]
  simp

theorem holomorphic_bound_zero : IntermediateFieldIndependence_2.hol_100 k (0 : K) = 0 := by
  have h : (Function.support fun P : Place_1 k K => P.valuation_pow_degree_le_of_total_degree_le (0 : K)) = ∅ := by
    ext P; simp [valuation_eq_exp_neg_order]
  unfold IntermediateFieldIndependence_2.hol_100 CartierDivisor.witt_vector_of_family
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  ext P
  simp [valuation_eq_exp_neg_order]

theorem divisor_degree_eq (D : CartierDivisor k K) (s : Finset (Place_1 k K)) (hs : D.support ⊆ s) :
    D.divisor_degree_1 = ∑ P ∈ s, max 0 (-D P) :=
  Finsupp.sum_of_support_subset D hs (fun _ n => max 0 (-n)) (fun _ _ => by simp)

theorem map_ne_zero_and_degree_eq (D : CartierDivisor k K) (s : Finset (Place_1 k K)) (hs : D.support ⊆ s) :
    D.finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ s, D P :=
  Finsupp.sum_of_support_subset D hs (fun _ n => n) (fun _ _ => rfl)

theorem divisor_degree_nonneg (D : CartierDivisor k K) : 0 ≤ D.divisor_degree_1 := by
  rw [divisor_degree_eq D D.support subset_rfl]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem degree_eq_divisor_degree (f : K) : (frobenius_filtration_independence_bound k f : ℤ) = (IntermediateFieldIndependence_2.hol_100 k f).divisor_degree_1 :=
  Int.toNat_of_nonneg (divisor_degree_nonneg _)

theorem frobenius_filtration_bound_zero : frobenius_filtration_independence_bound k (0 : K) = 0 := by
  unfold frobenius_filtration_independence_bound
  rw [holomorphic_bound_zero]
  simp [CartierDivisor.divisor_degree_1]

variable [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem holomorphic_order_eq_valuation_exponent {f : K} (hf : f ≠ 0) (P : Place_1 k K) : IntermediateFieldIndependence_2.hol_100 k f P = P.valuation_pow_degree_le_of_total_degree_le f := by
  have h : (Function.support fun P : Place_1 k K => P.valuation_pow_degree_le_of_total_degree_le f).Finite := L.algebraic_relation k K f hf
  unfold IntermediateFieldIndependence_2.hol_100 CartierDivisor.witt_vector_of_family
  rw [dif_pos h]
  rfl

theorem mem_support_of_order_ne_zero {f : K} (hf : f ≠ 0) {P : Place_1 k K} (h : P.valuation_pow_degree_le_of_total_degree_le f ≠ 0) :
    P ∈ (IntermediateFieldIndependence_2.hol_100 k f).support := by
  rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent L hf]; exact h

theorem pole_bound_eq_sum {f : K} (hf : f ≠ 0) (s : Finset (Place_1 k K))
    (hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s) :
    (frobenius_filtration_independence_bound k f : ℤ) = ∑ P ∈ s, max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) := by
  rw [degree_eq_divisor_degree, divisor_degree_eq _ s]
  · exact Finset.sum_congr rfl fun P _ => by rw [holomorphic_order_eq_valuation_exponent L hf]
  · intro P hP
    rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent L hf] at hP
    exact hs P hP

theorem pole_sum_eq_sum_neg_orders {f : K} (hf : f ≠ 0) (s : Finset (Place_1 k K))
    (hs : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (P.valuation_pow_degree_le_of_total_degree_le f) = ∑ P ∈ s, max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) := by
  have h0 : (IntermediateFieldIndependence_2.hol_100 k f).finrank_adjoin_le_card_of_galois_labels = 0 := L.algebra_condition_12 k K f hf
  rw [map_ne_zero_and_degree_eq _ s (fun P hP => hs P (by rwa [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent L hf] at hP))] at h0
  have h1 : ∑ P ∈ s, IntermediateFieldIndependence_2.hol_100 k f P = ∑ P ∈ s, (max 0 (P.valuation_pow_degree_le_of_total_degree_le f) - max 0 (-P.valuation_pow_degree_le_of_total_degree_le f)) :=
    Finset.sum_congr rfl fun P _ => by
      rw [holomorphic_order_eq_valuation_exponent L hf]; simp only [max_def]; split_ifs <;> omega
  rw [h1, Finset.sum_sub_distrib] at h0
  linarith

theorem valuation_exponent_inv_3 {f : K} (hf : f ≠ 0) (P : Place_1 k K) : P.valuation_pow_degree_le_of_total_degree_le f⁻¹ = -P.valuation_pow_degree_le_of_total_degree_le f := by
  have h := L.intermediate_field_polynomial_condition_holds_6 k K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf] at h
  have h1 : P.valuation_pow_degree_le_of_total_degree_le (1 : K) = 0 := by
    have := L.field_algebra_condition k K P 1 one_ne_zero
    rwa [map_one] at this
  omega

end w_arith.EffectiveForm_1.IdealGenerators_1
