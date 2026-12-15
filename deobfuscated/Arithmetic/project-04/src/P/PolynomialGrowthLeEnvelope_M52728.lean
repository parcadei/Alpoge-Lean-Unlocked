import P.IterateGrowthBounds_M33989
import P.ExistsChartForParameterFiber_M09188

set_option autoImplicit false
namespace UniformPoints_1.EffectiveValuation.W
open Set
open UniformPoints_1.W (has_normalized_inverse_data E auxiliary_matrix_minor differential_height_operator_expansion)
theorem polynomial_growth_le_envelope (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : has_normalized_inverse_data 7 3 s (s ^ 4 + 1) := .resolution_step_of_smooth (.pow .measure_singleton_eq_zero .exists_exponential_counting_parameters)
  have n : has_normalized_inverse_data 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.measure_singleton_eq_zero le_rfl) (.mul (.measure_singleton_eq_zero le_rfl) (.mul (.measure_singleton_eq_zero le_rfl) (.mul t t)))
  exact has_normalized_inverse_data.mono (j := 9) (.add (.pow .exists_exponential_counting_parameters n) (.mul n (has_normalized_inverse_data.add t t).mono))
theorem uniform_finite_bound_of_valuation (exists_monic_division_degree_bound : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (uniform_points_principle : UniformPoints_1.W.iterate_growth_valuation_restriction_condition) (torsion_orbit_matrix_bound : UniformPoints_1.W.theta_addition_law_of_etale_solutions) : UniformPoints_1.W.valuation_over_condition := by
  refine ⟨_, polynomial_growth_le_envelope, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D exists_valuation_comparison_family ι _ ξ top cs x1 rel commuting_span_involution_bound
  obtain ⟨μ, _, w, period_growth, r1, r2, add_le_mul_add_div⟩ := lifted_constraint_subspace (n := s ^ 4) ξ
  replace period_growth := period_growth.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, mul_pow_add_sq_le, ch⟩ := prods_1 w
  have d := uniform_points_principle k K
  have d1 : ∀ a, auxiliary_matrix_minor k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, auxiliary_matrix_minor k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, auxiliary_matrix_minor k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases add_le_mul_add_div i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have analytic_complexity_bound := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos period_growth), x, r1.trans mul_pow_add_sq_le, ((d ι _ ξ x _ _).2.1 analytic_complexity_bound).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ period_growth))),
    fun m g h => torsion_orbit_matrix_bound k K fg σ z D exists_valuation_comparison_family ι ξ top s m g x1 rel commuting_span_involution_bound fun O u y i exists_local_derivation_coordinates c => ?_⟩
  obtain ⟨b, exi_122, unit_subspace, hb⟩ := ch O
  have quotient_valuation_subring := (exists_monic_division_degree_bound k K fg σ O u i exists_local_derivation_coordinates).2.1
  rcases c with ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ | c
  · choose J blo_104 using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (curve_point_vanishing_of_fiber_hypotheses.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext blo_104
    exact h O b J ⟨⟨exi_122, unit_subspace, u, i, exists_local_derivation_coordinates, fun j n => hb _ (r1 (c1 j n)) (quotient_valuation_subring j)⟩, .inl curve_point_vanishing_of_fiber_hypotheses⟩
  · have distinguished_exponent_value : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J blo_104 using fun a => hb (u a) (distinguished_exponent_value a) (quotient_valuation_subring a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext blo_104
    exact h O b J ⟨⟨exi_122, unit_subspace, _, i, exists_local_derivation_coordinates, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => mul_pow_add_sq_le (distinguished_exponent_value j), i, exists_local_derivation_coordinates⟩⟩
end UniformPoints_1.EffectiveValuation.W
