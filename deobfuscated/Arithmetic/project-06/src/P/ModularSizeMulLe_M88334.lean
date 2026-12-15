import P.LogHouseMulLe_M48891
import P.DerivativeCoeffTotalDegreeLe_M15702

namespace w_arith.AllDegreesForm_1
open NumberField Polynomial Ari_102 w_arith.D translated_modular_norm

private theorem modular_size_mul_le {F : Type} [Field F] [NumberField F] (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := by
  unfold lie_hom_of_commutator
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · show house ((x : F) * (y : F)) ≤ _
    exact (house_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

private theorem singular_etale_chart_of_witt_map {F : Type} [Field F] [NumberField F] {a N p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* witt_vector_ring p) {G : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicPolynomial a N G) :
    CommonFormallyEtaleHypersurfaceChart a N (witt_polynomial_map σ G) where
  monic := (hG.monic.map _).map _
  deg := by rw [witt_polynomial_map, (hG.monic.map _).natDegree_map, hG.monic.natDegree_map, hG.deg]
  hom i hi := by
    rw [witt_polynomial_map, Polynomial.coeff_map, Polynomial.coeff_map]
    exact ((hG.hom i hi).map σ).map witt_constant_coeff_1

theorem number_field_integrality_condition_35 : weierstrass_integral_basis_condition := by
  intro ci cg hi hg a N F _ _ G α β lam Λ hD
  obtain ⟨E₁, h_loc_9427, hl₁, h₁⟩ := hi a N F G α β lam Λ hD
  obtain ⟨E₂, h_loc_11752, hl₂, h₂⟩ := hg a N F G α β lam Λ hD
  refine ⟨E₁ * E₂, mul_ne_zero h_loc_9427 h_loc_11752, ?_, fun p _ σ hu hp => ?_⟩
  · have := modular_size_mul_le E₁ E₂
    push_cast
    linarith [add_mul (ci a N : ℝ) (cg a N) (1 + Λ)]
  · rw [map_mul, IsUnit.mul_iff] at hu
    have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
    exact ⟨hD.data.a1, hD.data.N2, singular_etale_chart_of_witt_map σ hD.form, (hD.data.homogeneous_pred.of_map hinj).map _,
      h₁ p σ hu.1 hp, h₂ p σ hu.2 hp⟩

theorem combined_degree_integrality_bound : integral_coefficient_bound combined_degree_bound_3 :=
  number_field_integrality_condition_35 _ _ integral_estimate_core_bound integral_estimate_iteration_bound

end w_arith.AllDegreesForm_1
