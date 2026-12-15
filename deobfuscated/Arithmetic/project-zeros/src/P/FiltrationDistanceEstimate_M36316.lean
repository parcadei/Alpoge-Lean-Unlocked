module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.PrimeSizeBound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

theorem filtration_distance_estimate {P : Nat.Primes} {Γ : Type} {Z : characteristic_locus → Γ} {x t ρ : (w.A.res P).M.F} (hρ : bou_100 Z ρ)
    {ε m : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hm : 0 ≤ m) (hp : dist (filtration_level_condition_bounded_filtration_map Z x) t ≤ ε)
    (hx : dist x ρ ≤ m + 4 * ε) (hxn : isi_100 t ^ 2 + m ^ 2 - 2 * ε * m ≤ isi_100 x ^ 2) :
    dist ρ t ^ 2 ≤ 20 * ε * (m + isi_100 t + 1) := by
  have hc := box_cone_and_is_closed_of_bounded_parameters (X := (w.A.res P).M.F) Z
  obtain ⟨-, -, -, -, h5⟩ := closed_cone_projection_spec hc.1 hc.2 x
  have key := h5 ρ hρ
  have h_loc_5588 : filtration_level_condition_bounded_filtration_map Z x = Had_100.proj {y | bou_100 Z y} x := rfl
  rw [← h_loc_5588, show matrix_family_bilinear_form x ρ = (isi_100 x ^ 2 + isi_100 ρ ^ 2 - dist x ρ ^ 2) / 2 from rfl] at key
  set p := filtration_level_condition_bounded_filtration_map Z x with h_arg_135
  have hpn : isi_100 p ≤ isi_100 t + ε := by
    have := dist_triangle p t 0
    simp only [isi_100] at *
    linarith
  have hpn0 : 0 ≤ isi_100 p := dist_nonneg
  have h_le_5484 : 0 ≤ isi_100 t := dist_nonneg
  have has_matrix_derivative_at_ratio : 0 ≤ dist x ρ := dist_nonneg
  have has_deriv_at_linear_mul_difference : dist x ρ ^ 2 ≤ (m + 4 * ε) ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hx 2
  have hp2 : isi_100 p ^ 2 ≤ (isi_100 t + ε) ^ 2 := pow_le_pow_left₀ hpn0 hpn 2
  have ha : dist ρ p ^ 2 ≤ 2 * ε * isi_100 t + 10 * ε * m + 17 * ε ^ 2 := by nlinarith
  have h_loc_16003 := dist_triangle ρ p t
  have analytic_polynomial_condition_of_special_linear : 0 ≤ dist p t := dist_nonneg
  have ha0 : 0 ≤ dist ρ p := dist_nonneg
  have hsq : dist ρ t ^ 2 ≤ 2 * dist ρ p ^ 2 + 2 * ε ^ 2 := by
    have h1 : dist ρ t ^ 2 ≤ (dist ρ p + dist p t) ^ 2 := pow_le_pow_left₀ dist_nonneg h_loc_16003 2
    nlinarith [sq_nonneg (dist ρ p - dist p t)]
  nlinarith

end ExtendedRiemannHypothesis_1.complex_period_condition.PrimeSizeBound
