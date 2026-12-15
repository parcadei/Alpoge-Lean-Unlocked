import P.HomogeneousEliminationData_M21129

set_option autoImplicit false
noncomputable section
open UniformSpace
open Matrix hiding vec
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem matrix_condition_of_analytic_bounds : differential_continuity_hypothesis → continuous_differential_condition_1 → exists_homogeneous_metric_data_3 → weighted_evaluation_condition → exists_local_linear_family_correction → analytic_differentiation_bound := by
  rintro of h_loc_6176 valuation_bound_polynomial_eval eigenvalue_valuation_eq_of_integral_left_mul local_congruence_of_intertwining n N d J _ θ ⟨m, Γ, Z, ε, K, hθ⟩ k a b U G pro_100 s hs
  have h := fun t ht => hθ (G t) (valuation_bound_polynomial_eval n N k d a b J U G pro_100 t ht)
  have pj : ∀ t ∈ U, HomogeneousMetricData d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨O, scheme_over_field, h_mem_485, Φ, μ', mt, triangle_defect⟩ := local_congruence_of_intertwining n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) pro_100 pj s hs
  obtain ⟨rk, hig⟩ := h_loc_6176 n (Fin m → ℂ) Γ (Z (G s)) (K (G s)) (E k) O (fun t => Z (G t)) (fun t => K (G t)) Φ μ' ∅ mt
  generalize (K (G s)).exi_111 = r at rk
  have ex : ∀ t, ∃ β : Fin r → Completion (K (G t)).S, t ∈ O → ∃ ι : EuclideanSpace ℂ (Fin r × Fin r) →ₗᵢ[ℂ] analytic_parameter_space_3, (K (G t)).P.IntegralDifferentialBasis β ∧
      ∀ ξ μ, bounded_algebraic_relation d (G t) ξ (ε (G t)) μ → θ (G t) ξ = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (completion_tuple β ((K (G t)).translated_coordinate_estimate μ))) := fun t => by
    by_cases ht : t ∈ O
    · obtain ⟨β, p⟩ := (h t (h_mem_485 ht)).2 r (rk t ht).1
      exact ⟨β, fun _ => p⟩
    · exact ⟨fun _ => 0, fun x => absurd x ht⟩
  choose β hβ using ex
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ t ht).elim fun _ p => p.1
  refine ⟨r, O, θ', _, scheme_over_field, hi, fun t ht v w => ?_⟩
  obtain ⟨ι, fr, hι⟩ := hβ t ht
  have key : ∀ v, exists_rational_intertwiner_of_weight_vanishing d θ G t v = ((√(r : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (θ' t v)) := fun v => by
    obtain ⟨μ, hμ⟩ := (eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a b J U G (fun t => Z (G t)) (fun t => ε (G t)) pro_100 pj t (h_mem_485 ht) v).1
    have c := (of n _ Γ _ (K (G t)) r (β t) fr _ μ ((rk t ht).2 v) ((eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J _ _ _ _ (pj t (h_mem_485 ht))).2.2 μ hμ).1).2.1 (triangle_defect t ht v μ hμ)
    rw [(e t ht v).trans c]
    exact hι _ μ hμ
  rw [key, key, inner_smul_left, inner_smul_right, ι.inner_map_map, ← mul_assoc, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg r), Complex.ofReal_natCast]
end ProjectiveVarieties_1.centralizes_rational_vector
