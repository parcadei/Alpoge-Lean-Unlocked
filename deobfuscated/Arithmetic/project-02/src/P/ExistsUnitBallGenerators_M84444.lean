import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField
open scoped NNReal

namespace ValuationExtension_9

theorem exists_unit_ball_generators {ι : Type} (S : Finset ι) (o₁ o₂ : ι → ℤ)
    (h : ∀ i ∈ S, o₁ i ≠ 0 ∨ o₂ i ≠ 0) : ∃ n : ℕ, ∀ i ∈ S, o₁ i + n * o₂ i ≠ 0 := by
  refine ⟨1 + ∑ j ∈ S, (o₁ j).natAbs, fun i hi he => ?_⟩
  have hle : (o₁ i).natAbs ≤ ∑ j ∈ S, (o₁ j).natAbs :=
    Finset.single_le_sum (f := fun j => (o₁ j).natAbs) (fun j _ => Nat.zero_le _) hi
  by_cases h2 : o₂ i = 0
  · rw [h2, mul_zero, add_zero] at he
    exact (h i hi).elim (· he) (· h2)
  · have h1 : o₁ i = -((1 + ∑ j ∈ S, (o₁ j).natAbs : ℕ) * o₂ i) := eq_neg_of_add_eq_zero_left he
    have habs : (o₁ i).natAbs = (1 + ∑ j ∈ S, (o₁ j).natAbs) * (o₂ i).natAbs := by
      rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]
    have hpos : 1 ≤ (o₂ i).natAbs := Int.natAbs_pos.mpr h2
    have hm := Nat.mul_le_mul_left (1 + ∑ j ∈ S, (o₁ j).natAbs) hpos
    rw [mul_one] at hm
    omega

theorem eq_one_of_exponent_eq_zero {x : ℝ≥0} (hx : x ≠ 0) (h : eta_100 x = 0) : x = 1 := by
  have hl : Real.log x = 0 := by simpa [eta_100] using h
  rcases Real.log_eq_zero.mp hl with h0 | h1 | hm
  · exact absurd (by exact_mod_cast h0) hx
  · exact_mod_cast h1
  · have := x.coe_nonneg
    linarith

end ValuationExtension_9

theorem valuation_extension_result_1 : common_valuation_comparison_condition := by
  intro c hL hR hU L Ω _ _ _ t hb p q ⟨a₁, ha₁, hp⟩ ⟨a₂, ha₂, hq⟩
  classical
  obtain ⟨N, -, hs, -⟩ := hL L Ω t hb IterateUpperBound.box_parametrization_bot {a₁, a₂}
  obtain ⟨hme_108, π, -, -, h_loc_11950⟩ := hR L Ω t hb N
  let x₁ : N.1 := ⟨a₁, hs a₁ (by simp)⟩
  let x₂ : N.1 := ⟨a₂, hs a₂ (by simp)⟩
  have hx₁ : x₁ ≠ 0 := fun h => ha₁ (congrArg Subtype.val h)
  have hx₂ : x₂ ≠ 0 := fun h => ha₂ (congrArg Subtype.val h)
  have int_109 := (c.algebraic_relation L N.1 x₁ hx₁).union (c.algebraic_relation L N.1 x₂ hx₂)
  obtain ⟨n, hn⟩ := ValuationExtension_9.exists_unit_ball_generators int_109.toFinset (fun P => P.valuation_pow_degree_le_of_total_degree_le x₁) (fun P => P.valuation_pow_degree_le_of_total_degree_le x₂)
    fun P hP => by simpa using hP
  refine ⟨a₁ * a₂ ^ n, mul_ne_zero ha₁ (pow_ne_zero _ ha₂), fun b hb1 => ?_⟩
  have hu : 0 < b.exists_adjoin_coeffs_of_valuation_cover N := (hU L Ω t hb N b).1
  have e₁ : eta_100 (b.1 a₁) = (π b).valuation_pow_degree_le_of_total_degree_le x₁ * b.exists_adjoin_coeffs_of_valuation_cover N := h_loc_11950 b x₁
  have e₂ : eta_100 (b.1 a₂) = (π b).valuation_pow_degree_le_of_total_degree_le x₂ * b.exists_adjoin_coeffs_of_valuation_cover N := h_loc_11950 b x₂
  have v₁ : b.1 a₁ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₁
  have v₂ : b.1 a₂ ≠ 0 := (Valuation.ne_zero_iff _).mpr ha₂
  have e : eta_100 (b.1 (a₁ * a₂ ^ n)) = eta_100 (b.1 a₁) + n * eta_100 (b.1 a₂) := by
    rw [map_mul, map_pow, val_131 v₁ (pow_ne_zero _ v₂), matrix_bounds_of_pow]
  rw [hb1, multiplier_one, e₁, e₂] at e
  have hr : (((π b).valuation_pow_degree_le_of_total_degree_le x₁ + n * (π b).valuation_pow_degree_le_of_total_degree_le x₂ : ℤ) : ℝ) * b.exists_adjoin_coeffs_of_valuation_cover N = 0 := by
    push_cast
    linear_combination -e
  have hsum : (π b).valuation_pow_degree_le_of_total_degree_le x₁ + n * (π b).valuation_pow_degree_le_of_total_degree_le x₂ = 0 := by
    exact_mod_cast (mul_eq_zero.mp hr).resolve_right hu.ne'
  have hP : π b ∉ int_109.toFinset := fun hP => hn _ hP hsum
  simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hP
  have l₁ : eta_100 (b.1 a₁) = 0 := by rw [e₁, hP.1]; simp
  have l₂ : eta_100 (b.1 a₂) = 0 := by rw [e₂, hP.2]; simp
  exact ⟨hp b (ValuationExtension_9.eq_one_of_exponent_eq_zero v₁ l₁), hq b (ValuationExtension_9.eq_one_of_exponent_eq_zero v₂ l₂)⟩

end w_arith.IntermediateFieldIndependence_2
