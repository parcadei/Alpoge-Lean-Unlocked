import P.InseparableResidueComparison_M45289
import P.PowerBasisDifferentBound_M76304
set_option autoImplicit false

noncomputable section
open estimate_le_of_index_le.ConvexCoordinateChart MvPolynomial
namespace ProjectiveVarieties_1.E
def HomogeneousForms.mk (v : ℕ → ℕ) (t : ℕ → ℂ) : ModularDivisibilityData := ⟨v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, fun j => coefficient_ratio_formula fun w => HomogeneousForms.pow_100 (v 0) (v 1) (v 2) (v 8) t (.inl (j, w)),
  fun i => HomogeneousForms.pow_100 (v 0) (v 1) (v 2) (v 8) t (.inr (.inl i)), fun i j => HomogeneousForms.pow_100 (v 0) (v 1) (v 2) (v 8) t (.inr (.inr (i, j)))⟩
open HomogeneousForms in
theorem degree_condition_of_effective_level : EffectiveLevelHypotheses → polynomial_degree_condition := by
  intro f P definable_of_prime_presentations co E hE
  obtain ⟨L⟩ := f.log
  obtain ⟨G, cG, h⟩ := exists_bounded_graph_polynomials L f.toNormalLevelSubgroup f.chart_primitive_recursive (fun v t => P (mk v t)) (fun Γ v k E wed_100 hk hE =>
    have q := exists_auxiliary_polynomial_of_no_factor f.toNormalLevelSubgroup Γ (v · 0) (v · 1) (v · 2) (v · 8) (wed_100 0) (wed_100 2)
    definable_of_prime_presentations Γ (fun a => mk (v a) (Γ.arr a)) k (wed_100 1) (wed_100 2) (wed_100 3) (wed_100 4) (wed_100 5) (wed_100 6) (wed_100 7) (wed_100 8) hk q.1 q.2.1 q.2.2 E hE) (fun v t => co _) hE 9
  refine ⟨G, cG, fun σ ⟨s, N, n, d, a, b, e, T, F, y, g⟩ ⟨l, dg⟩ => ?_⟩
  dsimp only at l dg
  obtain ⟨v, q, k⟩ := h σ (fun i => [σ, s, N, n, d, a, b, e, T].getD i 0) fun i => by
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> omega
  have e0 : v 0 = σ := q 0 (by omega)
  have e1 : v 1 = s := q 1 (by omega)
  have e2 : v 2 = N := q 2 (by omega)
  have spe_100 : v 3 = n := q 3 (by omega)
  have finite_prime_condition_of_max_valuation_diff : v 4 = d := q 4 (by omega)
  have integral_polynomial_hypothesis_of_aux_conditions : v 5 = a := q 5 (by omega)
  have eval_zero_combination_eq_sq : v 6 = b := q 6 (by omega)
  have h_loc_14860 : v 7 = e := q 7 (by omega)
  have differential_control_of_integrality : v 8 = T := q 8 (by omega)
  clear q l
  subst e0 e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq h_loc_14860 differential_control_of_integrality
  obtain ⟨t, rfl, rfl, rfl⟩ := exists_theta_mem_mul_with_smul_identity L f.toNormalLevelSubgroup F dg y g
  exact k t
end ProjectiveVarieties_1.E
