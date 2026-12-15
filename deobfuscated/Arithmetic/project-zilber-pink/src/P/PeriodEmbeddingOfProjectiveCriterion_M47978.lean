import P.ExistsIntermediateFieldDescent_M42255
import P.ThetaLevelHypotheses_M28264
import P.ExistsGeneratorsWithCoordinateRatios_M60748
import P.UniformMatrixEstimateOfArithmetic_M83979

set_option autoImplicit false
namespace ArithmeticAlgebra.polynomial_continuity_condition_17
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation
theorem period_embedding_of_projective_criterion (a : EmbeddingWeightHypotheses) {g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯} (b : B.D.Base M θ 𝒯) (M0 : 0 < M)
    (h3 : 3 ∣ M) (go : ∃ c 𝒯, is_admissible_matrix.Num_100 g M c 𝒯) (local_congruence_of_intertwining : ∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (B.X r) (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ) 𝒯) 
    (al : ∀ (l : B.L r) x, lie_subspace_compatible l x → SiegelGeometry.F.matrix_domain_condition (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) ∧
      SiegelGeometry.F.dim (B.X r) (SiegelGeometry.F.exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) (mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) = dyadic_quadratic_valuation_bound l x) : SeparatingLevelCoordinates B r M θ := by
  refine ⟨⟨M0, h3, go, _, b⟩, local_congruence_of_intertwining, fun x u z v => ?_, al⟩
  obtain ⟨c, 𝒮, go⟩ := go
  obtain ⟨_, local_congruence_of_intertwining⟩ := local_congruence_of_intertwining
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒮 go
  refine ⟨fun p => ?_, ?_⟩
  · obtain ⟨p1, p2⟩ := ArithmeticMatrix.M.elimination_of_nonzero_pairing p (local_congruence_of_intertwining.ne _ v)
    obtain ⟨γ, c, e⟩ := combine_algebra_blocks.sep _ u.1 _ v.1 p1
    obtain ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    exact ⟨γ, c, δ, d, x, rfl, Prod.ext e e'⟩
  · rintro ⟨γ, c, δ, d, y, rfl, rfl⟩
    exact ArithmeticMatrix.T.homogeneous_elimination_sum (((combine_algebra_blocks.mem γ).1 c).2 _ u.1) ((b.sep _ u.2 _ v.2).2 ⟨δ, d, rfl⟩)
theorem auxiliary_polynomial_substitution_1 {r : ℕ} : ∀ S ∈ (⊥ : is_admissible_matrix.Sub r), S.IsSymm := fun S u => by rw [show S = 0 from u]; exact Matrix.isSymm_zero
theorem finite_condition_of_embedding_weight (a : EmbeddingWeightHypotheses) (f : AlgebraicPolynomials.ThetaLevelHypotheses 7) : transformation_condition_1 := fun g M l r B κ _ θ 𝒯 b =>
  have h3 := AlgebraicPolynomials.prime_power_modulus_comparison l
  (f.lb.multiadditive_extension g M l r ⊥ auxiliary_polynomial_substitution_1).elim fun 𝒟 =>
    period_embedding_of_projective_criterion a b l.1 h3 (f.lb.good g M l) (f.period_lattice_transform g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (f.uniform_matrix_estimate_of_arithmetic g M l r ⊥ 𝒟 h3 B κ θ 𝒯 b)
theorem etale_solution_transfer (a : EmbeddingWeightHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) : separating_level_coordinates_of_base := fun g =>
  is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (a.b.admissible_submodule_condition_1 g)) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (period_lattice_transform g) (uniform_matrix_estimate_of_arithmetic a polynomial_bound_of_canonical_heights period_lattice_transform al g)))
    fun _ M0 ⟨⟨go, mu⟩, period_lattice_transform, al⟩ h3 r B κ _ θ 𝒯 b => (mu r ⊥ auxiliary_polynomial_substitution_1).elim fun 𝒟 =>
      period_embedding_of_projective_criterion a b M0 h3 go (period_lattice_transform r ⊥ 𝒟 h3 B κ θ 𝒯 b).1 (al r ⊥ 𝒟 h3 B κ θ 𝒯 b)
end ArithmeticAlgebra.polynomial_continuity_condition_17
