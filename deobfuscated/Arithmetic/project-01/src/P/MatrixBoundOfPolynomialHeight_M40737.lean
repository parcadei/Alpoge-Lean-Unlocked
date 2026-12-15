import P.BoundedLatticePairsOfMem_M20449

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem matrix_bound_of_polynomial_height : PolynomialHeightCalculus → weighted_element_condition_at_zero := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, hθ⟩ k U G pro_100 s hs
  have eigenvalue_valuation_eq_of_integral_left_mul := o.box_residue
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.spanning_family_vanishing_criterion n N _ d a 0 J _ _ pro_100 t ht
    obtain ⟨e, γ, -, c⟩ := pro_100.canonical
    obtain ⟨Γ', q, -⟩ := o.AnalyticPolynomials_1 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  have up := fun t (ht : t ∈ U) => (o.polynomial_differentiation_condition_1 n a _ _ _ _ _ (h t ht).2.1).2.2.2.2.1
  obtain ⟨O, scheme_over_field, h_mem_485, Φ, μ', mt, triangle_defect, definable_coordinate_bounds⟩ := o.AnalyticRegularity_1 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) pro_100 pj rfl
    (fun t => Γ (G t)) (fun t ht => (h t ht).2.1.analytic_germ_comparison_1) s hs
  choose Ψ hΨ using fun t : O => o.is_adjoint_weight_basis n a _ _ _ _ _ (h t (h_mem_485 t.2)).2.1 _ _ _ _ _ (Φ t) (h s hs).2.1 (definable_coordinate_bounds t)
  have mt' := (o.PolynomialLimits n (Z (G s)) (E k) O (fun t => Z (G t)) Φ μ' mt).2 a (Γ (G s)) (Y (G s)) (π (G s)) (Ω (G s))
    (fun t => Γ (G t)) (fun t => Y (G t)) (fun t => π (G t)) (fun t => Ω (G t)) Ψ (h s hs).2.1 (fun t ht => (h t (h_mem_485 ht)).2.1) hΨ
  obtain ⟨rk, hig⟩ := o.SmoothCoordinates n (Fin m → ℂ) 𝒢 (Y (G s)) (K (G s)) (E k) O (fun t => Y (G t)) (fun t => K (G t)) Ψ
    (fun t v => μ' t v ∘ π (G t)) ∅ mt'
  generalize (K (G s)).exi_111 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] analytic_parameter_space_3,
      (K (G t)).P.IntegralDifferentialBasis β ∧ ∀ ξ μ, bounded_algebraic_relation d (G t) ξ (ε (G t)) μ →
        θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (completion_tuple β ((K (G t)).translated_coordinate_estimate (μ ∘ π (G t))))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_mem_485 ht)).2.2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, scheme_over_field, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, exists_rational_intertwiner_of_weight_vanishing d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) pro_100 pj t (h_mem_485 ht) v).1
    have valuation_det_le_of_span : continuous_linear_family_condition (μ' t v ∘ π (G t) - μ ∘ π (G t)) := (up t (h_mem_485 ht) (μ' t v - μ)).2.1 (triangle_defect t ht v μ hμ)
    have c := (o.analytic_subfield_condition n _ 𝒢 _ (K (G t)) r (β t) fr _ (μ ∘ π (G t)) ((rk t ht).2 v)
      ((up t (h_mem_485 ht) μ).1 ((eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J _ _ _ _ (pj t (h_mem_485 ht))).2.2 μ hμ).1)).2.1 valuation_det_le_of_span
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties_1.centralizes_rational_vector
