import P.IsIntegralOfPrimeLocalTests_M62199
import P.PowerSeriesMapOfDerivations_M60898

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem matrix_differential_of_polynomial_bound : AnalyticHypotheses → polynomial_bound_condition_3 → local_section_transform_pullback_1 := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : AnalyticLocalSection n Z.M) (a : differentiable_chart_transitions c) (b : differentiable_chart_transitions c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.period_function_space n
  have cont_diff_at_smul_fderiv_apply : ∀ c c' : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → differentiable_chart_transitions c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.exists_preimage_of_mem_degree_zero _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : AnalyticLocalSection n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, ResidueBasisLifts μ c W x → ResidueBasisLifts μ c' (fun y => trdeg_of_independent_coordinate_polynomials c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, tez_100, twm_100⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, h_le_7708, polynomial_bound_transform⟩ := ContinuousDifferential_1.power_series_map_of_derivations (cont_diff_at_smul_fderiv_apply c c' a b x' m) tez_100 k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg dist_le_of_approximates_linear polynomial_bound_transform).symm⟩
    have r : local_linear_field μ c' (c' x') = (trdeg_of_independent_coordinate_polynomials c c' (c x') ∘L local_linear_field μ c (c x')) ∘L trdeg_of_independent_coordinate_polynomials c' c (c' x') := by
      rw [local_linear_field, local_linear_field, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have legendre_parameter := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have h_le_5680 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = dist_le_of_approximates_linear (((1 : ℂ) • T + trdeg_of_independent_coordinate_polynomials c c' (c x') ∘L fderiv ℝ W (c x')) ∘L trdeg_of_independent_coordinate_polynomials c' c (c' x'))
    rw [r, h_le_5680, h_le_5680, (G.2.2 1 T _).1, (G.1 T h_le_7708).2.2.2.2.1, smul_zero, zero_add, legendre_parameter, legendre_parameter, twm_100]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : local_section_map w c' =ᶠ[𝓝 (c' x)] fun y => trdeg_of_independent_coordinate_polynomials c c' (c (c'.symm y)) (local_section_map w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show local_section_map w c' (c' x') = trdeg_of_independent_coordinate_polynomials c c' (c (c'.symm (c' x'))) (local_section_map w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, local_section_map, local_section_map, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg dist_le_of_approximates_linear h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, integral_of_derivation_valuation_bounds⟩ := t x
    have e : local_section_value_1 Ω c =ᶠ[𝓝 (c x)] fun y => (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c₁ y)).det * local_section_value_1 Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show local_section_value_1 Ω c (c x') = (exists_section_derivative_matrix (trdeg_of_independent_coordinate_polynomials c c₁ (c x'))).det * local_section_value_1 Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, local_section_value_1, local_section_value_1, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ integral_of_derivation_valuation_bounds).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (local_section_value_1 Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((ContinuousDifferential_1.differentiable_at_jacobian_det (cont_diff_at_smul_fderiv_apply c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [local_section_transform_3, local_section_transform_3, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end ProjectiveVarieties_1.centralizes_rational_vector
