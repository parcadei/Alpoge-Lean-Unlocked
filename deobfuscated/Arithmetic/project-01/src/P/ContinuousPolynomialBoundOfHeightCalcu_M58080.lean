import P.BoundedLatticePairsOfMem_M20449
import P.SymplecticSimilitudeProductTransport_M86240
set_option autoImplicit false
noncomputable section
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector UniformSpace
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem continuous_polynomial_bound_of_height_calculus : PolynomialHeightCalculus → bounded_weighted_element_exists := by
  intro o n N d a J
  have om := o.finite_witnesses_for_derivation_defect_drop
  have definable_of_prime_presentations := o.analytic_subfield_condition
  obtain ⟨m, ⟨𝒢⟩⟩ := o.extend_with_witnesses n
  have h1 : ∀ G : J → GeneratedDegreeBound N, ∃ (Z Y : CompactChartedSpace n) (ε : Z.M → transform_compatible N) (Γ : Z.M → ℂ) (π : Y.M → Z.M) (Ω : Y.M → ℂ),
      (∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N) (Γ' : Z'.M → ℂ), HomogeneousMetricData d G Z' ε' ∧ chart_polynomial_condition_1 a Z' Γ') → HomogeneousMetricData d G Z ε ∧ Isc_100 a Z Γ Y π Ω := fun G => by
    by_cases h : ∃ (Z' : CompactChartedSpace n) (ε' : Z'.M → transform_compatible N) (Γ' : Z'.M → ℂ), HomogeneousMetricData d G Z' ε' ∧ chart_polynomial_condition_1 a Z' Γ'
    · obtain ⟨Z, ε, Γ, p, q⟩ := h
      obtain ⟨Y, π, Ω, r⟩ := o.singleton_height_bound_iff n a Z Γ q
      exact ⟨Z, Y, ε, Γ, π, Ω, fun _ => ⟨p, r⟩⟩
    · have Z : CompactChartedSpace n := @CompactChartedSpace.mk n Empty _ _ _ (ChartedSpace.empty _ _) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) fun x => x.elim
      exact ⟨Z, Z, fun _ => 0, fun _ => 0, id, fun _ => 0, fun q => (h q).elim⟩
  choose Z Y ε Γ π Ω int_109 using h1
  have K := fun G => (om n _ 𝒢 (Y G)).1.some
  choose b hb using fun G => ((om n _ 𝒢 (Y G)).2 (K G)).2
  have ι := fun r => (PolynomialSpan_3.symplectic_similitude_product_transport (Fin r × Fin r)).some
  have h2 : ∀ G, ∃ θ : (J → GeneratedDegreeBound N) →ₗ[ℂ] analytic_parameter_space_3, HomogeneousMetricData d G (Z G) (ε G) ∧ Isc_100 a (Z G) (Γ G) (Y G) (π G) (Ω G) → ∀ ξ μ, bounded_algebraic_relation d G ξ (ε G) μ →
      θ ξ = ((√((K G).exi_111 : ℝ) : ℝ) : ℂ)⁻¹ • ι _ (exi_110 (completion_tuple (b G) ((K G).translated_coordinate_estimate (μ ∘ π G)))) := fun G => by
    by_cases h : HomogeneousMetricData d G (Z G) (ε G) ∧ Isc_100 a (Z G) (Γ G) (Y G) (π G) (Ω G)
    swap
    · exact ⟨0, fun q => (h q).elim⟩
    have v := fun ξ => (o.box_residue.1 n N d J G ξ _ _ h.1).2
    have c := (o.polynomial_differentiation_condition_1 n a _ _ _ _ _ h.2).2.2.2.2.1
    have f := fun ξ μ coordinate_values μ' p q => definable_of_prime_presentations n _ 𝒢 _ (K G) _ _ (hb G) (μ ∘ π G) (μ' ∘ π G) ((c _).1 ((v ξ).2 μ p).1) ((c _).1 ((v coordinate_values).2 μ' q).1)
    refine (PolynomialSpan_3.exists_linear_combination_witness (fun ξ μ => bounded_algebraic_relation d G ξ (ε G) μ) _ (v 0).1 (fun t ξ μ coordinate_values μ' p q => ⟨_, ((v ξ).2 μ p).2.2 t coordinate_values μ' q, ?_⟩)
      fun μ μ' p q => ?_).imp fun _ h _ => h
    · rw [show (t • μ + μ') ∘ π G = t • (μ ∘ π G) + μ' ∘ π G from rfl, ((f _ _ _ _ p q).1 t).2, map_add, map_add, map_add, map_smul, map_smul,
        map_smul, smul_add, smul_comm]
    · have e := (c (μ - μ')).2.1 (((v 0).2 μ p).2.1 μ' q)
      rw [show (μ - μ') ∘ π G = μ ∘ π G - μ' ∘ π G from rfl] at e
      rw [(f _ _ _ _ p q).2.1 e]
  choose θ hθ using h2
  refine ⟨θ, m, 𝒢, Z, Y, ε, Γ, π, Ω, K, fun G h => ⟨(int_109 G h).1, (int_109 G h).2, ?_⟩⟩
  rintro _ rfl
  exact ⟨b G, ι _, hb G, hθ G (int_109 G h)⟩
end ProjectiveVarieties_1.centralizes_rational_vector
