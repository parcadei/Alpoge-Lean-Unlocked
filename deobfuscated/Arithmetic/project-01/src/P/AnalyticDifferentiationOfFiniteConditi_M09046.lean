import P.HomogeneousEliminationData_M21129
import P.SymplecticSimilitudeProductTransport_M86240
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector UniformSpace
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem analytic_differentiation_of_finite_conditions : exterior_operator_data_nonempty → projective_image_lifted_basis_condition → differential_continuity_hypothesis → weighted_evaluation_condition → exists_lattice_theta_function := by
  intro ge om definable_of_prime_presentations eigenvalue_valuation_eq_of_integral_left_mul n N d J
  obtain ⟨m, ⟨Γ⟩⟩ := ge n
  have h1 : ∀ G : J → GeneratedDegreeBound N, ∃ (Z : CompactChartedSpace n) (ε : Z.M → transform_compatible N), (∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N), HomogeneousMetricData d G Z' ε') →
      HomogeneousMetricData d G Z ε := fun G => by
    by_cases h : ∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N), HomogeneousMetricData d G Z' ε'
    · exact h.imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨@CompactChartedSpace.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim,
        fun _ => 0, fun q => (h q).elim⟩
  choose Z ε int_109 using h1
  have K := fun G => (om n _ Γ (Z G)).1.some
  choose b hb using fun G => ((om n _ Γ (Z G)).2 (K G)).2
  have ι := fun r => (PolynomialSpan_3.symplectic_similitude_product_transport (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → GeneratedDegreeBound N) →ₗ[ℂ] analytic_parameter_space_3, HomogeneousMetricData d G (Z G) (ε G) → ∀ ξ μ, bounded_algebraic_relation d G ξ (ε G) μ →
      θ ξ = ((√((K G).exi_111 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exi_110 (completion_tuple (b G) ((K G).translated_coordinate_estimate μ))) := fun G => by
    by_cases h : HomogeneousMetricData d G (Z G) (ε G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (eigenvalue_valuation_eq_of_integral_left_mul.1 n N d J G ξ _ _ h).2
    have f := fun ξ μ coordinate_values μ' p q => definable_of_prime_presentations n _ Γ _ (K G) _ _ (hb G) μ μ' ((v ξ).2 μ p).1 ((v coordinate_values).2 μ' q).1
    refine (PolynomialSpan_3.exists_linear_combination_witness (fun ξ μ => bounded_algebraic_relation d G ξ (ε G) μ) _ (v 0).1 (fun a ξ μ coordinate_values μ' p q => ⟨_, ((v ξ).2 μ p).2.2 a coordinate_values μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [((f _ _ _ _ p q).1 a).2, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_add, smul_comm]
    · rw [(f _ _ _ _ p q).2.1 (((v 0).2 μ p).2.1 μ' q)]
  choose θ hθ using h2
  refine ⟨θ, m, Γ, Z, ε, K, fun G h => ⟨int_109 G h, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (int_109 G h)⟩

end ProjectiveVarieties_1.centralizes_rational_vector
