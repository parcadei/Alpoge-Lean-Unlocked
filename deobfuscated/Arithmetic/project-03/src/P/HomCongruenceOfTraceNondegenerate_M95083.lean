module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.HeightOneBalls
open Finset NumberField IsDedekindDomain power_series_derivative_condition
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def prime_valuation_neighborhood (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ power_series_derivative_condition.valuation_subgroup q k}

def analytic_coordinates_of_denominator_ne_zero (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - analytic_coordinates_of_denominator_ne_zero Δ + 1

def hom_congruence_of_trace_nondegenerate (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + analytic_coordinates_of_denominator_ne_zero Δ * ((valuation_pow_degree_le_of_total_degree_le q c - m c) / analytic_coordinates_of_denominator_ne_zero Δ)

theorem denominator_factor_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < analytic_coordinates_of_denominator_ne_zero Δ := by
  unfold analytic_coordinates_of_denominator_ne_zero; omega

theorem trace_congruence_le_exponent (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : hom_congruence_of_trace_nondegenerate q m Δ c ≤ valuation_pow_degree_le_of_total_degree_le q c := by
  have h := denominator_factor_pos hΔ
  unfold hom_congruence_of_trace_nondegenerate
  have := Int.mul_ediv_add_emod (valuation_pow_degree_le_of_total_degree_le q c - m c) (analytic_coordinates_of_denominator_ne_zero Δ)
  have := Int.emod_nonneg (valuation_pow_degree_le_of_total_degree_le q c - m c) h.ne'
  linarith

theorem nondegenerate_bound_with_error (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : valuation_pow_degree_le_of_total_degree_le q c < hom_congruence_of_trace_nondegenerate q m Δ c + analytic_coordinates_of_denominator_ne_zero Δ := by
  have h := denominator_factor_pos hΔ
  unfold hom_congruence_of_trace_nondegenerate
  have := Int.mul_ediv_add_emod (valuation_pow_degree_le_of_total_degree_le q c - m c) (analytic_coordinates_of_denominator_ne_zero Δ)
  have := Int.emod_lt_of_pos (valuation_pow_degree_le_of_total_degree_le q c - m c) h
  linarith

theorem eq_or_le_valuation_ratio (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ valuation_subgroup q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * valuation_pow_degree_le_of_total_degree_le q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := valuation_div_sub_one_ge q h₀ he h
  have := nondegenerate_bound_with_error q m hΔ c₀
  unfold lift analytic_coordinates_of_denominator_ne_zero at *
  omega

theorem quotient_sub_mem_valuation_subgroup {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : valuation_pow_degree_le_of_total_degree_le q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ valuation_pow_degree_le_of_total_degree_le q c) (ht₀ : t₀ - t ∈ valuation_subgroup q (n + g))
    (h_mem_1062 : u₀ - t * c ∈ valuation_subgroup q (n + g + e)) : c - u₀ / t₀ ∈ valuation_subgroup q (g + e) := by
  have h_ne_zero_476 : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [valuation_neg] at h; omega
  have h_loc_10613 : valuation_pow_degree_le_of_total_degree_le q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := min_order_le_order_add_2 q hd ht (by rw [← h1]; exact h_ne_zero_476)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have h_loc_10168 := min_order_le_order_add_2 q h_ne_zero_476 (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, valuation_neg] at h_loc_10168
    omega
  have hnum : c * t₀ - u₀ ∈ valuation_subgroup q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (valuation_subgroup q (n + g + e)).sub_mem ?_ h_mem_1062
    exact valuation_subgroup_antitone q (by omega) (mul_mem_valuation_subgroup q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := mul_mem_valuation_subgroup q hnum (inv_ne_zero h_ne_zero_476)
  rw [valuation_exponent_inv_3, h_loc_10613] at this
  exact valuation_subgroup_antitone q (by omega) this

end Corollaries_1.SumProduct_1.HeightOneBalls
