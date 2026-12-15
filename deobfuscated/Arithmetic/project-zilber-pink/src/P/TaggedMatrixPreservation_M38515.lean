import P.FiniteRelationWitnesses_M18392

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {n : ℕ} (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ)
structure HolomorphicWeightForm (k : ℕ) (χ : complex_coordinate_condition n ℚ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IntegralDifferentialBasis D μ₀ μ B}
  wt : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ∀ g : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ, g.det ≠ 0 → f (Matrix.of B * g) * g.det ^ k = f B
  index : ∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * f B
  scaled_span_pow_mul_mem : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a →
    ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C * (1 + ∑ i, ∑ j, |a i j|) ^ N
def affine_pullback_mem : Set (complex_coordinate_condition n ℂ → ℂ) := {F | ∃ (k : ℕ) (s : Finset (complex_coordinate_condition n ℚ)) (f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ),
  (∀ χ ∈ s, HolomorphicWeightForm D μ₀ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
    ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}
def e2 (ξ : complex_coordinate_condition n ℂ) : transform_compatible n ℂ := 1 + ad D.L ℂ ξ + (2 : ℂ)⁻¹ • ad D.L ℂ ξ ^ 2
def ApproximateRootTranslations.box_parametrization_bot : ApproximateRootTranslations n := { D with u := ⊥, low := fun x h => by simp [show x = 0 by simpa using h, transfer_invariant_valuation_predicate] }
structure TaggedMatrixPreservation {g : ℕ} (r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r) where
  ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation (g + r) ℚ
  α : Matrix (Fin B.D.n) (Fin n) ℚ
  σ : complex_coordinate_condition n ℂ → B.P r
  auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲 ∧ ∀ A, A ∈ is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ↔ ∃ x ∈ D.u, A = ρ x
  exists_integral_commutator_expansion : ∀ x, is_admissible_matrix.rational_block_condition (ρ x) ∧ α * ad D.L ℚ x = ad B.D.L ℚ (α *ᵥ x) * α ∧ ∀ y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  inj : α.rank = B.D.n ∧ (∀ x, ρ x = 0 → α *ᵥ x = 0 → x = 0) ∧ ρ D.w = -is_admissible_matrix.quotient_curve_label g r ∧
    ∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, α *ᵥ x = 0 → ∀ y ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0
  pt : ∀ μ (x : B.P r), (μ ∈ prime_quotient_substitution_relations D μ₀ ∧ x = σ μ) ↔ (x ∈ B.X r ∧ block_mem_lie_algebra_iff x.2 = I • (α.map (Rat.cast : ℚ → ℂ) *ᵥ μ) ∧
    is_admissible_matrix.transfer_invariant_valuation_predicate x.1 = (2 * I) • ∑ i, μ i • is_admissible_matrix.toC (ρ (Pi.single i 1)))
  col : Set.BijOn (fun (v : Fin r → complex_coordinate_condition n ℚ) i => ∑ j, ρ (v j) (is_admissible_matrix.spe_100 g r (.inl i)) (is_admissible_matrix.spe_100 g r (.inr (.inr j))))
    {v | ∀ j, v j ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 1} Set.univ
  exists_kernel_vector_or_bounded_multiplier : ∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 2, (∀ i j, (2 * ρ s i j).den = 1) → ∀ i, (s i).den = 1
variable {D μ₀} {g r : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
def TaggedMatrixPreservation.root_system_element (U : RootCorootAxioms n) : B.L r := (LieSubalgebra.lieSpan ℚ _ (e.ρ '' U),
  Submodule.span ℚ {z | ∃ x ∈ U, ∃ a, B.ρ a = is_admissible_matrix.algebraic_descent_of_valuation_tests (e.ρ x) ∧ z = fib_100.thi_100 B.e a (e.α *ᵥ x)})
def TaggedMatrixPreservation.matrix_subgroup_level_condition (M : ℕ) (Γ : Subgroup (matrix_transformation_group n)) : Prop := is_arithmetic_subgroup D μ₀ Γ ∧
  (∀ γ ∈ Γ, ∃ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∃ δ ∈ B.D.norm_kronecker_eq_mul M, e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧
    ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * SiegelGeometry.exists_derivation_over_algebraic_extension β.1 = SiegelGeometry.exists_derivation_over_algebraic_extension β.1 * e.ρ x) ∧
  ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, (e.σ μ' ∈ mem_of_iterate_smul_relation M {e.σ μ} ↔ Eqv D.box_parametrization_bot Γ μ μ') ∧
    (e.σ μ' ∈ mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) (e.σ μ)) ↔ Eqv D Γ μ μ')
end
def valuation_derivation_principle (Q : ∀ (n : ℕ), ApproximateRootTranslations n → complex_coordinate_condition n ℂ → Prop) : Prop := ∀ n D μ₀, μ₀ ∈ homogeneous_system_of_integral_extension D → Q n D μ₀
def affine_embedding_principle (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : complex_coordinate_condition n ℂ) (g r : ℕ) (B : PeriodDomainRepresentation g) (𝔲 : is_admissible_matrix.Sub r), TaggedMatrixPreservation D μ₀ r B 𝔲 → Prop) : Prop :=
  valuation_derivation_principle fun n D μ₀ => ∀ g r B 𝔲 e, Q n D μ₀ g r B 𝔲 e
def field_tower_derivation_property (Q : ∀ (n : ℕ) (D : ApproximateRootTranslations n) (_ : complex_coordinate_condition n ℂ) (κ : Type) [Fintype κ], (complex_coordinate_condition n ℂ → κ → ℂ) → Subgroup (matrix_transformation_group n) → Prop) : Prop :=
  period_representation_condition fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : TaggedMatrixPreservation D μ₀ r B 𝔲) Γ, μ₀ ∈ homogeneous_system_of_integral_extension D → e.matrix_subgroup_level_condition M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def coordinate_ratio_analyticity_and_matrix_ode : Prop := ∀ n (D : ApproximateRootTranslations n) J₀, PrincipalPartBasis D J₀ → ∃ (D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin n) ℚ), α.rank = D'.n ∧
  (∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α) ∧ (∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, α *ᵥ x = 0 ↔ ∀ y ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, ad D.L ℚ x *ᵥ y = 0) ∧
  D'.y₀ = exists_positive_trace_ratio α *ᵥ J₀ ∧ Set.BijOn (exists_positive_trace_ratio α).mulVec (connectedComponentIn {J | PrincipalPartBasis D J} J₀) D'.X ∧
  ∀ J ∈ connectedComponentIn {J | PrincipalPartBasis D J} J₀, ∀ z ∈ transfer_invariant_valuation_predicate D.L D.w ℚ 0, α *ᵥ z = 0 → cartier_operator_of_perfect_field z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ (J - J₀) = 0
def tagged_matrix_analytic_condition : Prop := valuation_derivation_principle fun _ D μ₀ => ∃ g r, ∃ (B : PeriodDomainRepresentation g), ∃ 𝔲, Nonempty (TaggedMatrixPreservation D μ₀ r B 𝔲)
def local_conjugate_weight_compatibility : Prop := affine_embedding_principle fun _ D μ₀ g _ _ 𝔲 e => dyadic_quadratic_valuation_bound (e.root_system_element ⊤) (e.σ μ₀) = mollify_support_and_fderiv D μ₀ ∧ Module.finrank ℚ 𝔲 = Module.finrank ℚ D.u ∧
  (∀ U : RootCorootAxioms _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → ∀ μ ∈ exists_uniform_specialization_bounds D μ₀ U, SmallRangeSequence (e.root_system_element U) (e.σ μ) ∧
    (D.u ≤ U → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ (e.root_system_element U).1) ∧ analytic_sequence_of_auxiliary_hypotheses (e.root_system_element U) (e.σ μ) = e.σ '' exists_uniform_specialization_bounds D μ₀ U) ∧
  ∀ l, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, SmallRangeSequence l (e.σ μ) → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → ∃ U : RootCorootAxioms _, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    exists_uniform_specialization_bounds D μ₀ U = {μ' ∈ prime_quotient_substitution_relations D μ₀ | e.σ μ' ∈ analytic_sequence_of_auxiliary_hypotheses l (e.σ μ)}
def intermediate_valuation_condition_2 : Prop := valuation_derivation_principle fun n D μ₀ => ∃ (B₀ A : Matrix (Fin n) (Fin (mollify_support_and_fderiv D μ₀)) ℂ) (Ω : Set (complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ)) (Φ : complex_coordinate_condition (mollify_support_and_fderiv D μ₀) ℂ → complex_coordinate_condition n ℂ),
  IsOpen Ω ∧ Convex ℝ Ω ∧ Set.BijOn Φ Ω (prime_quotient_substitution_relations D μ₀) ∧ AnalyticOnNhd ℝ Φ Ω ∧ Φ 0 = μ₀ ∧ ad D.L ℂ μ₀ * A = -A ∧ Aᵀ * B₀ = 1 ∧
  (∀ w ∈ Ω, IntegralDifferentialBasis D μ₀ (Φ w) ((e2 D (-(A *ᵥ w)))ᵀ * B₀ :)) ∧ ∀ μ μ' F, IntegralDifferentialBasis D μ₀ μ F → IntegralDifferentialBasis D μ₀ μ' F → μ = μ'
def zilber_pink_height_bound_13 : Prop := valuation_derivation_principle fun n D μ₀ => (∀ a b, real_matrix_condition D μ₀ a → real_matrix_condition D μ₀ b → real_matrix_condition D μ₀ (a * b) ∧ real_matrix_condition D μ₀ a⁻¹) ∧
  (∀ μ ∈ prime_quotient_substitution_relations D μ₀, (∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2, (1 + ad D.L ℂ s) *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀) ∧
    (∃ a s, real_matrix_condition D μ₀ a ∧ s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2 ∧ μ = (a.map ofReal * (1 + ad D.L ℂ s)) *ᵥ μ₀) ∧
    ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N) ∧
  ∀ Γ Γ', is_arithmetic_subgroup D μ₀ Γ → is_arithmetic_subgroup D μ₀ Γ' → ∃ Λ ≤ Γ ⊓ Γ', is_arithmetic_subgroup D μ₀ Λ ∧
    ∀ γ : matrix_transformation_group n, real_matrix_condition D μ₀ (γ.1.map Int.cast) → ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
def analytic_matrix_condition_4 : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ, is_arithmetic_subgroup D μ₀ Γ →
  (∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W ↔ SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W ∧ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) W = W) ∧
  ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ T ⊆ prime_quotient_substitution_relations D μ₀, T.Finite → μ ∉ is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) T → ∃ F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0
def even_theta_relations_condition_5 : Prop := affine_embedding_principle fun _ _ _ _ _ _ _ e => SiegelGeometry.ThresholdIndexedPath fun M => ∃ Γ, e.matrix_subgroup_level_condition M Γ
def infinite_place_condition : Prop := field_tower_derivation_property fun _ D μ₀ _ _ Θ _ => ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family Θ) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (affine_pullback_mem D μ₀) W
def graded_vanishing_filtration_bound_1 : Prop := ∀ (G : holds_after_finite_extension.TranslatedThresholdFamily) (m : Type) [Fintype m] (U : holds_after_finite_extension.siegel_uniformization_1 G m) P (Λ : Subgroup (holds_after_finite_extension.GermExpressionBound G)) (φ : holds_after_finite_extension.invariant_forms_submodule G → ℂ), holds_after_finite_extension.uniformization_ideal_condition U P →
  IsPreconnected U.Ω → Λ ≤ U.Γ → (Λ.subgroupOf U.Γ).FiniteIndex → AnalyticOnNhd ℂ φ U.Ω →
  (∀ γ ∈ Λ, ∀ v ∈ U.Ω, φ (holds_after_finite_extension.act_on_analytic_coordinates γ v) = φ v) → holds_after_finite_extension.SublatticeShiftAndTailConditions U φ →
    ∃ U' : holds_after_finite_extension.siegel_uniformization_1 G (Option m), U'.Γ = Λ ∧ U'.Ω = U.Ω ∧ (U'.x = fun v o => o.elim (φ v) (U.x v)) ∧ ∃ P', holds_after_finite_extension.uniformization_ideal_condition U' P'
def archimedean_polynomial_condition : Prop := field_tower_derivation_property fun _ D μ₀ _ _ Θ Γ => ∀ W, SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) W → SiegelGeometry.F.Closed_1 (prime_quotient_substitution_relations D μ₀) (exists_valuation_comparison_family Θ) W
def analytic_matrix_condition_6 : Prop := valuation_derivation_principle fun _ D μ₀ => ∀ Γ S, is_arithmetic_subgroup D μ₀ Γ → dyadic_derivation_condition D μ₀ Γ S → SiegelGeometry.F.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) S
def integral_polynomial_implication_and_descent : Prop := absolute_value_hypothesis → hypersurface_action_compatibility → analytic_regularity_hypothesis_3 → infinite_place_bound_condition_2 → tagged_matrix_analytic_condition → local_conjugate_weight_compatibility → zilber_pink_height_bound_13 → analytic_matrix_condition_4 → even_theta_relations_condition_5 → infinite_place_condition → archimedean_polynomial_condition → analytic_matrix_condition_6 → (∀ S, even_theta_relations_hold S) → subgroup_domain_condition
end ArithmeticMatrix
