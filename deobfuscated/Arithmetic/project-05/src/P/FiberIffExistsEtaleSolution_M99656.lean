module
public import P.PolynomialExpressionBoundMapOfMonomial_M25349
public import P.EtaleSolutionEq_M45833

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace PolynomialFiberCharts
variable (F : PolynomialFiberCharts ρ)

theorem fiber_iff_exists_etale_solution {T : PolynomialGroupFunctor ρ} {R : Type} [CommRing R] [Algebra k R] {P : T.WittCoordinateLift R}
    {c : Fin (F.r₁ + 1)} : (∃ z, F.EtaleSolution T P c z) ↔ ∃ x, T.EtaleSolution P (F.exists_chart_for_parameter_fiber c) x ∧ IsUnit (aeval x (F.Φ c)) := by
  constructor
  · rintro ⟨z, hc, x, u, hx, hz⟩
    exact ⟨x, hx, IsUnit.of_mul_eq_one u (by rw [mul_comm, ← hz c, hc])⟩
  · rintro ⟨x, hx, hu⟩
    exact ⟨fun d => ↑hu.unit⁻¹ * aeval x (F.Φ d), hu.val_inv_mul, x, _, hx, fun d => rfl⟩

def group (hρ : Homogeneous_1 ρ) (T : PolynomialGroupFunctor ρ) (hT : ∀ j, T.AnalyticGroupCoordinatesAtOne j) : PolynomialGroupFunctor F.cubic_splitting_height_estimate where
  WittCoordinateLift := T.WittCoordinateLift
  group := T.group
  map := T.map
  map_id := T.map_id
  map_map := T.map_map
  AnalyticGroupCoordinatesAtOne _ := True
  EtaleSolution P c z := F.EtaleSolution T P c z
  etale_solution_reindex_iff h := ⟨h.1, F.aeval_cubic_splitting_eq_zero hρ h⟩
  smooth_coordinates_of_affine_open _ := trivial
  exists_etale_solution _ hc hz := F.exists_etale_solution hT hc hz
  ext := by
    rintro R _ _ P Q c z ⟨hc, x, u, hx, hz⟩ ⟨-, y, v, hy, hz'⟩
    rw [F.normalized_etale_chart_solution hx hc hz] at hx
    rw [F.normalized_etale_chart_solution hy hc hz'] at hy
    exact T.ext hx hy
  integral_scheme_condition_1 := by
    rintro R _ _ P i j z y ⟨-, x, u, hx, hz⟩ ⟨hyi, x', v, hx', hy⟩
    have hxx := T.integral_scheme_condition_1 hx hx'
    have wed_100 : v * aeval x' (F.Φ i) = 1 := by rw [← hy i, hyi]
    funext d
    rw [Pi.smul_apply, smul_eq_mul, hz d, hz i, hy d, hxx, aeval_smul_of_is_homogeneous (F.coordinate_is_homogeneous d),
      aeval_smul_of_is_homogeneous (F.coordinate_is_homogeneous i)]
    linear_combination (-(u * x (F.exists_chart_for_parameter_fiber i) ^ F.D * aeval x' (F.Φ d))) * wed_100
  smul := by
    rintro R _ _ P i j z w - ⟨-, x, u, hx, hz⟩ hw
    have h_inj_59 : aeval x (F.Φ i) = x (F.exists_chart_for_parameter_fiber i) * aeval x (F.polynomial_list_entry i) := by rw [F.eq_mul, map_mul, aeval_X]
    have wed_100 : (w * u * aeval x (F.polynomial_list_entry i)) * x (F.exists_chart_for_parameter_fiber i) = 1 := by rw [← hw, hz i, h_inj_59]; ring
    have hP := T.smul (hT (F.exists_chart_for_parameter_fiber i)) hx wed_100
    have h1 : (x (F.exists_chart_for_parameter_fiber i) * (w * u * aeval x (F.polynomial_list_entry i))) ^ F.D = 1 := by rw [mul_comm, wed_100, one_pow]
    refine ⟨by rw [Pi.smul_apply, smul_eq_mul, hw], _, w * u * x (F.exists_chart_for_parameter_fiber i) ^ F.D, hP, fun d => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, hz d, aeval_smul_of_is_homogeneous (F.coordinate_is_homogeneous d)]
    linear_combination (-(w * u * aeval x (F.Φ d))) * h1
  etale_solution_map_iff := by
    rintro R S _ _ _ _ f P c z ⟨hc, x, u, hx, hz⟩
    refine ⟨by show f (z c) = 1; rw [hc, map_one], fun l => f (x l), f u, T.etale_solution_map_iff f hx, fun d => ?_⟩
    show f (z d) = _
    rw [hz d, map_mul, ← AlgHom.comp_apply, comp_aeval]
  cover := by
    intro L _ _ P
    obtain ⟨j, x, hx⟩ := T.cover P
    obtain ⟨hxj, h_loc_25062⟩ := T.etale_solution_reindex_iff hx
    obtain ⟨d, rfl, eva_108⟩ := F.cover L j x hxj h_loc_25062
    exact ⟨d, fun e => (aeval x (F.Φ d))⁻¹ * aeval x (F.Φ e), inv_mul_cancel₀ eva_108, x, _, hx, fun e => rfl⟩
  isOpen := by
    intro R _ _ P c
    obtain ⟨I, hI⟩ := T.exists_ideal_detecting_etale_solution P (F.exists_chart_for_parameter_fiber c) (F.Φ c)
    exact ⟨I, fun S _ _ f => F.fiber_iff_exists_etale_solution.trans (hI S f)⟩

end PolynomialFiberCharts
end Corollaries_1.LogCotangent_1
