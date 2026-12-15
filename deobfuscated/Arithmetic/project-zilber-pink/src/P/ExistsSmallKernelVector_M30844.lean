import P.MultivariatePolynomialCondition_M47861
import P.ExistsSymplecticActionWithShift_M97442
import P.LiftResidueArray_M03519
import P.NumberFieldCoordinateConditions_M03694
import P.ExistsResidueSpecialization_M98585
import P.LocalModelCompatibility_M34731

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix MvPowerSeries
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData uniform_polynomial_criterion Gal_100 root_coroot_compatibility pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData mem_and_fixed_by_compatible_automorphisms SublatticeShiftAndTailConditions graded_family_bound_2 point_set_condition bounded_root_coordinate_condition AdjointReductionConditions ValuativeRankOneBounds IntegerRingDomain IsFiniteOrbitCover Frame)
open matrix_coordinate_polynomial (period_comparison_family IsRationalIsomorphismWithDenominators NondegenerateThetaFrame)
open scaled_measure_family (ParameterIdentities weighted_lie_basis_condition CartierFiltrationConditions FilteredNilpotentSystem)
section
variable (b b' : ℕ) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) {T : CompatibleLevelOperators} (o : ProjectiveRealization T D) (m : T.PadicComplexRealization)
def valuation_polynomial_growth_1 : Prop := (subgroup_coefficient_ring b fun p v => ∀ M ∈ filtered_action_condition D.n p, admissible_parameter_pair v C c 1 1 M 0) ∧
  AnalyticParametrization b fun p v => ∀ M j : ℕ, M.Coprime p → admissible_parameter_pair v C c 1 1 M j ∧ ∀ δ, SelfAdjointLieProjection v c 𝔱 δ → admissible_parameter_pair v C c p δ M j
def plane_map_condition : Prop := valuation_polynomial_growth_1 b C c 𝔱 ∧ AnalyticParametrization b fun _ v => MonomialPhaseOperator v C c
def subalgebra_compatibility (M r : ℕ) : Prop := AnalyticParametrization b fun _ v => ∀ Δ x, ValuationLinearAlgebra.GradedFractionGenerators o (bounded_hypersurface_transform D r M) Δ → o.pr x = c → m.WittCoordinateLift v.V x → polynomial_ideal_point_set_condition m v.V Δ x
def monodromy_comparison_with_witt_lifts : Prop := AnalyticParametrization b fun p v => ∀ δ x I τ, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → o.pr x = c → m.cartier_image_condition Alg_100 x → valuation_relation_condition m v.V x I τ → ∃ s Φ,
  monodromy_comparison_condition m v.V p s δ Φ x I τ ∧ ∀ w, DifferentialHeightData m v.V τ w → ∃ j, ∃ h ∈ m.A v.V ⊤, T.ideal_tuple_condition j h ∧ v.V.valuation (T.ev x h) = 1 ∧ ∀ y,
    v.V.valuation (T.ev y h) = 1 → power_series_evaluation_condition m v.V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) y → m.WittCoordinateLift v.V (s • δ • y) ∧ BoundedProductRing m v.V Φ (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) y
def root_coroot_valuation_condition (M r : ℕ) (U : RootCorootAxioms D.n) : Prop := ∀ x, o.pr x = c → sequence_index_bound m b x → ∀ I, ∃ W : Set (Fin (T.n + 1) → ℂ), W.Finite ∧
  (∀ ξ ∈ W, ∀ i, is_dependent_over_set b' (ξ i)) ∧ BoundedLatticePairs c o m I U ⊆ Submodule.span ℂ W ∧ AnalyticParametrization b' fun _ v => (∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, admissible_real_coordinates v C y) ∧
    ∀ Δ j j', ValuationLinearAlgebra.GradedFractionGenerators o (bounded_root_transform r M U) Δ → ∀ f ∈ m.B v.V ⊥, ∀ f' ∈ m.B v.V ⊥, T.ideal_tuple_condition j f → T.ideal_tuple_condition j' f' →
      (∀ y I τ, valuation_relation_condition m v.V y I τ → CompatibleRingLift v.V (τ f) ∧ CompatibleRingLift v.V (τ f')) → padic_matrix_polynomial_condition v.V Δ x (f * f') → ∃ g ∈ ({f, f'} : Set T.R),
        (∀ y, m.WittCoordinateLift v.V y → o.pr y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c → v.V.valuation (T.ev y g) < 1) ∧
          ∀ τ, valuation_relation_condition m v.V x I τ → ∀ ξ ∈ W, v.V.valuation (∑ b, coeff (.single b 1) (τ g) * ξ b) < 1
end
variable (F : ℕ → ℕ) (S : DerivationEmbeddingInvariance)
structure Z (R : ℕ) {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (C : D.LevelIndexedCoordinateFamily) (M : ℕ) (m : T.PadicComplexRealization) : Prop extends GeneratedFunctionAlgebra R o 1 C M m where
  eq : C = S.C D
def graded_family_principle (P : ∀ D : IsHypersurfacePresentation, D.LevelIndexedCoordinateFamily → ℕ → Prop) : Prop := ∀ D C R, C = S.C D → HeightGrowthBounds D R → P D C R
def hypersurface_rank_condition (P : ∀ D : IsHypersurfacePresentation, complex_coordinate_condition D.n ℝ → RootCorootAxioms D.n → ℕ → Prop) : Prop := ∀ D c 𝔱 R, TorsionUniformization_1 D c 𝔱 R → P D c 𝔱 R
def graded_family_property (P : ∀ D : IsHypersurfacePresentation, D.LevelIndexedCoordinateFamily → complex_coordinate_condition D.n ℝ → RootCorootAxioms D.n → ℕ → Prop) : Prop := ∀ D C c 𝔱 R, C = S.C D → TorsionUniformization_1 D c 𝔱 R → P D C c 𝔱 R
def uniform_realization_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily) (_ : ℕ) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → ℕ → Prop) : Prop := ∀ D C M T o m R, Z S R o C M m → P D C M T o m R
def uniform_projective_criterion (P : ∀ (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (_ : IntegralValuations.ArithmeticProjectorData D 𝔱) (_ : ℕ) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → ℕ → Prop) : Prop :=
  ∀ D 𝔱 ρ C M T o m R, RationalSymplecticTransport ρ R → Z S R o C M m → P D 𝔱 ρ M T o m R
def boundary_order_submodule (P : ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily) (_ : complex_coordinate_condition D.n ℝ) (_ : RootCorootAxioms D.n) (_ : ℕ) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → ℕ → Prop) : Prop :=
  ∀ D c 𝔱 M T o m R, TorsionUniformization_1 D c 𝔱 R → Z S R o (S.C D) M m → P D (S.C D) c 𝔱 M T o m R
def uniform_projective_property (P : ∀ (D : IsHypersurfacePresentation) (_ : RootCorootAxioms D.n) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → T.X → ℕ → Prop) : Prop :=
  ∀ D 𝔱 T o m x R, TorsionUniformization_1 D (ProjectiveRealization.pr o x) 𝔱 R → Z S R o (S.C D) 3 m → sequence_index_bound m R x → P D 𝔱 T o m x R

def analytic_integrality_condition : Prop := ∀ (D : IsHypersurfacePresentation) M R, HeightGrowthBounds D R → Ari_100 M R → ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Z S (F R) o (S.C D) M m ∧
  RationalBoxApproximation.DifferentialHeightData D M ((S.C D).θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin ((S.C D).r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * (S.C D).θ M y (ε i)
def affine_projective_realization_transport : Prop := uniform_realization_condition S fun D _ _ T o m R => ∀ D₁ C₁ M₁ T₁ (o₁ : ProjectiveRealization T₁ D₁) m₁ α (z : complex_coordinate_condition D.n ℝ), Z S R o₁ C₁ M₁ m₁ → IteratedIdealBounds R α → dependent_automorphy_entries ℝ R z →
  Top.AffineLieMorphism D₁ D α z → ∃ (T' : CompatibleLevelOperators) (m' : T'.PadicComplexRealization) (e : Ext m₁ m') (L : SeparatingLevelCoordinates T T'), T'.measure_compatibility ∧ entrywise_finite_place_sum m' R ∧ iterated_ratio_closure m' (F R) m L ∧ L.b ≤ F R ∧
    (∀ y, o.pr (L.l y) = exists_positive_trace_ratio α *ᵥ o₁.pr (e.x y) + z) ∧ ∀ j f, T'.ideal_tuple_condition j f → D₁.DifferentiablePointGerm fun y => T'.ev (e.x.symm (o₁.sec y)) f
def repeated_block_matrix : Prop := hypersurface_rank_condition fun D _ 𝔱 R => ∃ e : Module.Basis (Fin D.n) ℂ (complex_coordinate_condition D.n ℂ), (∀ i j, is_dependent_over_set (F R) (e i j)) ∧ ∀ i,
  (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧ ∀ g : transform_compatible D.n ℂ,
    (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ exists_uniform_bound_of_small_sq_integral 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
def analytic_regularity_1 : Prop := ∀ D 𝔱 R, One D 𝔱 → TorsionUniformization_1 D D.y₀ 𝔱 R → ∃ ρ : IntegralValuations.ArithmeticProjectorData D 𝔱, RationalSymplecticTransport ρ (F R)
def integral_matrix_witness_of_compatibility : Prop := hypersurface_rank_condition fun _ c 𝔱 R => ∀ U, root_coroot_compatibility c 𝔱 U → ∃ D₁ h_arg_2064 φ z, IntegralMatrixWitness c 𝔱 U D₁ h_arg_2064 φ z ∧ TorsionUniformization_1 D₁ D₁.y₀ h_arg_2064 (F R) ∧
  IteratedIdealBounds (F R) (φ.map Int.cast) ∧ dependent_automorphy_entries ℝ (F R) z
def scale_valuation_restriction_condition : Prop := ∀ D R, HeightGrowthBounds D R → (∃ c, D.complex_matrix_function_condition c ∧ dependent_automorphy_entries ℝ (F R) c) ∧ (Top.is_admissible_form D → ∃ 𝔱, TorsionUniformization_1 D D.y₀ 𝔱 (F R))
def idempotent_component_hom : Prop := ∀ D R e, HeightGrowthBounds D R → analytic_matrix_data.admissible_transform D e → (∀ i j, is_dependent_over_set (F R) (e i j : ℂ)) ∧ ∃ (k : ℕ) (a : Fin k → ℂ) (Y : Fin k → transform_compatible D.n ℤ),
  (∀ i, is_dependent_over_set (F R) (a i)) ∧ (∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) ∧ e.map Complex.ofReal = ∑ i, a i • intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le (Y i))
def product_locus_dimension_bound_1 : Prop := hypersurface_rank_condition fun _ c 𝔱 R => ∃ d ≤ F R, 0 < d ∧ ModularLinearAlgebra.GeneralPosition_1 c 𝔱 d
def padic_subfield_certificate_induction : Prop := differential_certificate_induction fun _ m R => Ab (F R) fun _ V => extended_lie_algebra.spanning_family_vanishing_criterion.bounded_lattice_pairs_of_mem m V
def matrix_descent_1 : Prop := graded_family_principle S fun D C R => ∀ k : ℕ, (∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i) → ∀ (σ : ℂ ≃+* ℂ) x x' x'' u u'' α β, (∀ a ∈ exists_germ_in_orbit (F R), σ a = a) →
  D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → C.GaloisLevelCompatibility σ x x' u → C.GaloisLevelCompatibility σ (trdeg_of_independent_coordinate_polynomials α x) x'' u'' → ScaledFiltrationCompatibility u u'' α β → ∀ i j,
    σ (C.θ 3 (trdeg_of_independent_coordinate_polynomials α x) i / (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k * C.θ 3 x j)) = C.θ 3 (trdeg_of_independent_coordinate_polynomials β x') i / (D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses β) x' ^ k * C.θ 3 x' j)
def finite_pair_index_1 : Prop := graded_family_principle S fun _ C R => ∀ M, Ari_100 M R → NormalizedWeightCoordinates C M (F R)

def polynomial_valuation_condition_12 : Prop := bounded_family_principle fun _ m R => Ab (F R) fun p V => PairedRepresentationBounds m V p
def valuation_polynomial_compatibility_2 : Prop := graded_family_principle S fun D C R => Ab (F R) fun p V => ∀ h y, admissible_weight.NaturalScalarFamilyCondition C y → admissible_real_coordinates (p := p) ⟨V, h⟩ C y → ∃ s, ∀ Q ∈ filtered_action_condition D.n p, admissible_weight.PeriodIsogenyData V C Q s y
def multivariate_valuation_condition_1 : Prop := graded_family_principle S fun D C R => ∃ q ≤ F R, 0 < q ∧ Ab (F R) fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, admissible_weight.Gen_100 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, WeightedPullbackData D D q α ∧ admissible_weight.Gen_100 ⟨V, h⟩ C (trdeg_of_independent_coordinate_polynomials α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (admissible_real_coordinates ⟨V, h⟩ C (trdeg_of_independent_coordinate_polynomials α y) → admissible_real_coordinates ⟨V, h⟩ C y)
def multivariate_polynomial_valuation_estimate : Prop := graded_family_principle S fun _ C R => ∃ Q ≤ F R, 0 < Q ∧ Ab (F R) fun p V => ∀ h s y, admissible_weight.PeriodIsogenyData V C Q s y → admissible_real_coordinates (p := p) ⟨V, h⟩ C y
def kernel_vector_polynomial_valuation_condition_1 : Prop := uniform_realization_condition S fun D C M T o m R => M = 3 → ∀ (σ : ℂ ≃+* ℂ) y y' u N A, (∀ a ∈ exists_germ_in_orbit R, σ a = a) → C.GaloisLevelCompatibility σ y y' u → 0 < N →
  admissible_weight.Sig_100 (D' := D) o 1 N A → m.Ari_100 A → ConjugatePeriodLattice (3 * N) (u (3 * N)) 1 → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧ ∀ x x' v, C.GaloisLevelCompatibility σ (admissible_weight.field_range_le_of_ratios_generate o 1 x) (admissible_weight.field_range_le_of_ratios_generate o 1 x') v → ConjugatePeriodLattice (3 * N) (v (3 * N)) 1 →
      (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.orbit_approximation σ Φ A x x'
def unit_valuation_locus_realization : Prop := uniform_realization_condition S fun D C M T o m R => (∀ y, D.complex_matrix_function_condition y → dependent_automorphy_entries ℝ R y → ∃ x, o.pr x = y ∧ sequence_index_bound m (F R) x) ∧ subgroup_coefficient_ring (F R) fun p v => PairedRepresentationBounds m v.V p ∧
  (∀ x, admissible_real_coordinates v C (o.pr x) ↔ ∃ t : ℂˣ, m.WittCoordinateLift v.V (t • x)) ∧ (∀ k h, MvPolynomial.IsHomogeneous h k → subgroup_domain_condition_1 v o m m.Γ {y | PeriodIsogenyData v C h y}) ∧
  (M = 3 → (∀ y y', integral_matrix_polynomial_bound.GermExpressionBound v C 3 0 y y' ↔ ∃ i, ScaledLaurentMonomialData v C i y ∧ ScaledLaurentMonomialData v C i y' ∧
      ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1) ∧ ∀ j, ∀ f ∈ m.A v.V ⊤, T.ideal_tuple_condition j f →
      ∃ k h, MvPolynomial.IsHomogeneous h k ∧ ∀ x, m.WittCoordinateLift v.V x → (PeriodIsogenyData v C h (o.pr x) ↔ v.V.valuation (T.ev x f) = 1)) ∧
  ∀ N j A, N.Coprime p → lie_word_compatibility v o (M * N) j A → m.SplitInvariantFrame v.V A → SublatticeShiftAndTailConditions v C (M * N) j ∧
    (∀ x x', integral_matrix_polynomial_bound.GermExpressionBound v C (M * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.ConjugatePeriodLattice v.V A (t • x) (t' • x')) ∧
    ∀ i f, has_normalized_inverse_data v C (3 * N) i f → subgroup_domain_condition_1 v o m A {y | ScaledLaurentMonomialData v C i y ∧ v.V.valuation (f y) = 1}

def mul_pair_matrix_eq_mul_single : Prop := ∀ D 𝔱 (ρ : IntegralValuations.ArithmeticProjectorData D 𝔱) M R, HeightGrowthBounds D R → RationalSymplecticTransport ρ R → Ari_100 M R → Ab (F R) fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* transform_compatible D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, μ g = pairing_condition_of_abs_det_le γ.1) → (∀ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ.1 ∈ Set.range μ) →
      ScaleDominates Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → WeightedPullbackData D D d η → η * η' = 1 → Commute η (pairing_condition_of_abs_det_le ρ.ω) →
    Gal_100 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def ultrafilter_weight_splitting_principle : Prop := uniform_projective_criterion S fun _ _ _ _ _ _ m R => Ab (F R) fun _ V => m.theta_family_condition V
def exists_small_kernel_vector_3 : Prop := uniform_projective_criterion S fun D 𝔱 ρ M T o m R => ∃ (d : ℕ) (x : T.X), d ≤ F R ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ sequence_index_bound m (F R) x ∧ Ab (F R) fun p V => PairedRepresentationBounds m V p ∧ m.theta_family_condition V ∧ m.WittCoordinateLift V x ∧ (∀ σ, ScaleDominates m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    (WeightFiltrationSplitting (exists_germ_in_orbit (F R)) V p → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), IntegralValuations.ReductionCompatible r →
      (∀ j, Gal_100 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, IntegralValuations.Inv_100 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) = (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) ^ p)
def prime_power_residue_ring : Prop := uniform_projective_criterion S fun _ 𝔱 ρ M T o m R => AnalyticParametrization (F R) fun r _ => subgroup_coefficient_ring (F r) fun p v => ∀ (δ : Fin T.n → T.G) Δ, ValuationLinearAlgebra.GradedFractionGenerators o (bounded_hypersurface_transform _ r M) Δ →
  (∀ j, Gal_100 v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, valued_number_field_extension_property.BoundedCentralizerWitness m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, ValuationLinearAlgebra.Ari_100 m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ
def DynamicalSetting_1 : Prop := uniform_projective_criterion S fun D _ _ M _ o m R => AnalyticParametrization (F R) fun r _ => subalgebra_compatibility (F r) D.y₀ o m M r

def kernel_vector_polynomial_valuation_condition : Prop := uniform_realization_condition S fun D _ M T o m R => (∀ r N U, ∃ Δ Δ', ValuationLinearAlgebra.GradedFractionGenerators o (bounded_hypersurface_transform D r N) Δ ∧ ValuationLinearAlgebra.GradedFractionGenerators o (bounded_root_transform r N U) Δ') ∧ (subgroup_coefficient_ring (F R) fun p v => ∀ N j : ℕ,
    N.Coprime p → ∃ A, lie_word_compatibility v o (M * N) j A ∧ ValuationLinearAlgebra.Ari_100 m A ∧ (j = 0 → N ∈ filtered_action_condition D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
      ∀ (d : ℕ) η A', d.Coprime p → WeightedPullbackData D D d (o.mat η) → lie_word_compatibility v o (M * N * d ^ 2) j A' → A' ≤ exists_alg_equiv_of_fixed_values η A) ∧
  ∀ c 𝔱, TorsionUniformization_1 D c 𝔱 R → subgroup_coefficient_ring (F R) fun p v => ∀ (N : ℕ) j A δ, N.Coprime p → lie_word_compatibility v o (M * N) j A → SelfAdjointLieProjection v c 𝔱 (o.mat δ) →
    ∀ γ ∈ m.Γ, (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ρ (δ * γ * δ⁻¹) f = f) → γ ∈ A
def valuative_polynomial_bound_1 : Prop := uniform_realization_condition S fun _ C M T o m R => subgroup_coefficient_ring (F R) fun p v => ∀ σ y y' u Ψ (N : ℕ) j A, C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → AdmissibleSubobjectAction C o m M σ u Ψ →
  N.Coprime p → lie_word_compatibility v o (M * N) j A → (∀ f, Ψ f ∈ T.exists_base_coordinates_of_galois_stable_line A ↔ f ∈ T.exists_base_coordinates_of_galois_stable_line A) ∧ ∀ d ∈ m.Γ, ∀ d' ∈ m.Γ,
    (∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, Ψ (T.ρ d f) = T.ρ d' (Ψ f)) → characters_agree_on_domain v N j (pairing_condition_of_abs_det_le (u (N * p ^ j)) * o.mat d) (o.mat d' * pairing_condition_of_abs_det_le (u (N * p ^ j)))
def polynomial_valuation_condition_14 : Prop := ∀ (D : IsHypersurfacePresentation) M R, HeightGrowthBounds D R → Ari_100 M R → D.ultrafilter_bounded ⊤ D.y₀ → ∃ N₀ ≤ F R, 0 < N₀ ∧ ∀ p (v : PadicComplexValuation p) a N₁ i δ u u', p.Prime →
  N₀ = p ^ a * N₁ → WeightedPullbackData D D (p ^ i) δ → integral_matrix_polynomial_bound.Eqv p 3 δ 1 → p ≠ 3 → fib_100.CompatibleLieCongruences D u u' → (∀ z : transform_compatible D.n ℤ, (∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z) →
    ∀ N, 0 < N → ConjugatePeriodLattice N (u N * z) (z * u N)) → (∀ N, 0 < N → RationalAndLocalMatrixData v M 1 (N * N₁) 0 δ u → integral_matrix_polynomial_bound.Eqv p N δ (pairing_condition_of_abs_det_le (u N))) ∧
    ((∀ j, RationalAndLocalMatrixData v M 1 1 j δ u) → ∀ j, uniform_polynomial_criterion v D j δ (pairing_condition_of_abs_det_le (u (p ^ j))))
def multivariate_valuation_condition : Prop := ∀ D 𝔱 R, One D 𝔱 → TorsionUniformization_1 D D.y₀ 𝔱 R → AnalyticParametrization (F R) fun p _ => ∀ u u' j, fib_100.CompatibleLieCongruences D u u' → (∀ a ∈ 𝔱, fib_100.ProjectiveBoxChart u a a) →
  ∃ (d : ℕ) (θ : transform_compatible D.n ℚ) (B : transform_compatible D.n ℤ), d.Coprime p ∧ WeightedPullbackData D D d θ ∧ (∀ a ∈ 𝔱, θ *ᵥ a = a) ∧ (d : ℚ) • (θ - pairing_condition_of_abs_det_le (u (p ^ j))) = (p ^ j : ℚ) • pairing_condition_of_abs_det_le B
def mv_polynomial_valuation_criterion : Prop := uniform_realization_condition S fun D C M _ o m R => subgroup_coefficient_ring (F R) fun p v => (∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v C y → admissible_real_coordinates v C (trdeg_of_independent_coordinate_polynomials α y)) → ∀ d : ℕ, d.Coprime p →
  (d ∈ filtered_action_condition D.n p ∨ ∀ (N : ℕ) A, N.Coprime p → lie_word_compatibility v o (M * N) 0 A → m.SplitInvariantFrame v.V A) → ∀ η, WeightedPullbackData D D d (o.mat η) → preserves_product_and_polynomial m v.V (.zpowers η)
def valuation_extension_condition_129 : Prop := ∀ D (C : D.LevelIndexedCoordinateFamily) 𝔱 R, One D 𝔱 → C = S.C D → TorsionUniformization_1 D D.y₀ 𝔱 R → valuation_polynomial_growth_1 (F R) C D.y₀ 𝔱
def analytic_adjoint_reduction_condition : Prop := ∀ D (C : D.LevelIndexedCoordinateFamily) 𝔱 R, One D 𝔱 → C = S.C D → TorsionUniformization_1 D D.y₀ 𝔱 R → AnalyticParametrization (F R) fun _ v => MonomialPhaseOperator v C D.y₀
def even_theta_relations_condition_1 : Prop := graded_family_property S fun _ C c 𝔱 R => plane_map_condition (F R) C c 𝔱
def valuation_polynomial_of_uniformization : Prop := uniform_realization_condition S fun D C M _ o m R => ∀ c 𝔱 r, TorsionUniformization_1 D c 𝔱 R → plane_map_condition R C c 𝔱 → r.Prime → r ≤ R → subalgebra_compatibility R c o m M r → monodromy_comparison_with_witt_lifts (F R) c 𝔱 o m
def polynomial_valuation_condition_20 : Prop := boundary_order_submodule S fun _ C c 𝔱 M _ o m R => AnalyticParametrization (F R) fun r _ => ∀ U, root_coroot_compatibility c 𝔱 U → root_coroot_valuation_condition r (F r) C c o m M r U
def local_polynomial_valuation_condition : Prop := boundary_order_submodule S fun _ _ c _ M _ o m R => AnalyticParametrization (F R) fun r _ => subalgebra_compatibility (F r) c o m M r
def polynomial_valuation_condition_13 : Prop := boundary_order_submodule S fun _ _ _ _ M _ o m R => AnalyticParametrization (F R) fun p v => ∀ (N : ℕ) j A, N.Coprime p → lie_word_compatibility v o (M * N) j A → m.SplitInvariantFrame v.V A
def analytic_continuity_criterion : Prop := hypersurface_rank_condition fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → AnalyticParametrization (F R) fun r _ => AnalyticParametrization (F r) fun p v => (point_set_condition v (S.C D) r (3 * m) c ⊤ ∧
  ∀ U, root_coroot_compatibility c 𝔱 U → point_set_condition v (S.C D) r (3 * m) c U ∧ ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, admissible_real_coordinates v (S.C D) y) ∧
    ∀ M : ℕ, M.Coprime p → ∀ U, U = ⊤ ∨ root_coroot_compatibility c 𝔱 U → bounded_root_coordinate_condition v (S.C D) r (3 * m) (3 * M) c U
def valuation_comparison_condition_12 : Prop := hypersurface_rank_condition fun D _ _ R => (subgroup_coefficient_ring (F R) fun p v => ∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧ AnalyticParametrization (F R) fun p v => ∀ M j : ℕ,
  M.Coprime p → SublatticeShiftAndTailConditions v (S.C D) (3 * M) j ∧ mem_and_fixed_by_compatible_automorphisms v (S.C D) M j ∧ ∀ d : ℕ, d.Coprime p → graded_family_bound_2 v (S.C D) (S.C D) (3 * M) j d
def orbit_representative_with_local_condition : Prop := boundary_order_submodule S fun _ C c 𝔱 M T o m R => M = 3 → AnalyticParametrization (F R) fun p v => ∀ s δ Φ x I τ w y, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z (I 0)) = 1 → monodromy_comparison_condition m v.V p s δ Φ x I τ → DifferentialHeightData m v.V τ w → m.WittCoordinateLift v.V y → (∀ γ ∈ m.Γ, power_series_evaluation_condition m v.V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) (γ • y) →
    m.WittCoordinateLift v.V (s • δ • γ • y) ∧ BoundedProductRing m v.V Φ (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) (γ • y)) → ∃ γ ∈ m.Γ, power_series_evaluation_condition m v.V w (m.Γ ⊓ exists_alg_equiv_of_fixed_values δ m.Γ) (γ • y) ∧
      integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C (o.mat (δ * γ)) (o.pr y)
def filtered_action_and_adjoint_reduction : Prop := hypersurface_rank_condition fun D c 𝔱 R => ∀ m, 0 < m → m ≤ R → (subgroup_coefficient_ring (F R) fun p v => ∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
  AnalyticParametrization (F R) fun r _ => AnalyticParametrization (F r) fun _ v => ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m) c 𝔱 δ

def valuation_presentation_condition : Prop := ∀ D c 𝔱 M R, TorsionUniformization_1 D c 𝔱 R → Ari_100 M R → AnalyticParametrization (F R) fun p v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ → δ ∈ period_comparison_family D p M δ ∧
  ∃ S : Finset (transform_compatible D.n ℚ), S.card < 2 * p ^ mollify_support_and_fderiv D.L D.y₀ ∧ ∀ β ∈ period_comparison_family D p M δ, ∃ t ∈ S, t ∈ period_comparison_family D p M δ ∧ ∃ γ ∈ D.norm_kronecker_eq_mul M, β = t * pairing_condition_of_abs_det_le γ.1
def valuation_polynomial_lifting : Prop := uniform_realization_condition S fun D _ M T o m R => ∀ c 𝔱, TorsionUniformization_1 D c 𝔱 R → AnalyticParametrization (F R) fun p v => ∀ δ, SelfAdjointLieProjection v c 𝔱 (o.mat δ) →
  o.mat δ ∈ period_comparison_family D p M (o.mat δ) ∧ IsRationalIsomorphismWithDenominators m.Γ (o.mat ⁻¹' period_comparison_family D p M (o.mat δ)) (2 * p ^ T.n)
def theta_locus_cardinality_criterion : Prop := uniform_realization_condition S fun D C M _ o m R => ∀ c 𝔱, TorsionUniformization_1 D c 𝔱 R → plane_map_condition R C c 𝔱 → AnalyticParametrization (F R) fun p v => ∀ δ η x (d : ℕ), SelfAdjointLieProjection v c 𝔱 (o.mat δ) →
  o.pr x = c → m.cartier_image_condition Alg_100 x → d.Coprime p → WeightedPullbackData D D d (o.mat η) → m.WittCoordinateLift v.V (η • x) → ∃ η', WeightedPullbackData D D d (o.mat η') ∧
    o.mat (η' * δ * η⁻¹) ∈ period_comparison_family D p M (o.mat δ) ∧ NondegenerateThetaFrame m v.V p (η • x) (η' • x)
def stabilizer_index_and_conjugate_bounds : Prop := graded_family_property S fun D C c 𝔱 R => AnalyticParametrization (F R) fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 δ →
  integral_matrix_polynomial_bound.Stab v C 1 {β | ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ γ' ∈ D.norm_kronecker_eq_mul 3, β = pairing_condition_of_abs_det_le γ'.1 * (δ * pairing_condition_of_abs_det_le γ.1)}
def valuation_polynomial_hypothesis : Prop := boundary_order_submodule S fun _ C c 𝔱 M T o m R => M = 3 → AnalyticParametrization (F R) fun p v => ∀ δ x y i, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → o.pr x = c →
  T.ev x (m.z i) = 1 → m.WittCoordinateLift v.V y → analytic_index_list_1.BoundedSumFiltration m v.V p δ x y → integral_matrix_polynomial_bound.DifferentialGeneratingSystem v C (o.mat δ) (o.pr y)
def theta_transform_condition : Prop := boundary_order_submodule S fun _ C c 𝔱 M _ o m R => M = 3 → AnalyticParametrization (F R) fun _ v => ∀ δ, SelfAdjointLieProjection v c 𝔱 (o.mat δ) → matrix_coordinate_polynomial.HomogeneousIsogenyWitness v C o m δ
def filtration_even_theta_condition : Prop := hypersurface_rank_condition fun D c 𝔱 R => ∃ (d : ℕ) (δ₀ : transform_compatible D.n ℚ), d ≤ F R ∧ WeightedPullbackData D D d δ₀ ∧ trdeg_of_independent_coordinate_polynomials δ₀ c = c ∧ ∀ p (v : PadicComplexValuation p) m δ, p.Prime → ¬ p ∣ d →
  Gal_100 v 𝔱 m (Complex.I • block_mem_lie_algebra_iff c) δ → trdeg_of_independent_coordinate_polynomials δ c = c ∧ ∀ (s : ValuativeRankOneBounds) E (k : transform_compatible s.N v.V), Frame s c E → E * intermediate_field_of_polynomial_hypotheses δ₀ = k.map (↑) * E →
    ∃ g : transform_compatible s.N v.V, (p : ℂ) • (E * intermediate_field_of_polynomial_hypotheses δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def even_theta_relations_compatibility : Prop := uniform_projective_property S fun D 𝔱 _ o m x R => ∀ ε, ParameterIdentities (S.C D) o m ε → ∀ (s : ValuativeRankOneBounds) l (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) μ N₀ K
  (𝒢 : Set (IntegerRingDomain (S.C D) s K N₀)), weighted_lie_basis_condition s H μ → projective_point_field_condition s.L R → ∀ (p : ℕ) [Fact p.Prime], F R < p →
    ∀ (v : PadicComplexValuation p) r m₀ δ, CartierFiltrationConditions (S.C D) 𝔱 o m x v K r m₀ δ → ∀ 𝒜, integral_matrix_polynomial_bound.Inv_100 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm →
      ∃ Φ, integral_matrix_polynomial_bound.QuadraticValuationEstimates v (S.C D) s H 𝒜 Φ (o.pr x) (o.mat δ)

def even_theta_condition : Prop := uniform_projective_property S fun D 𝔱 _ o m x R => ∀ m₀ : ℕ, 0 < m₀ → m₀ ≤ R → ∃ r ≤ F R, r.Prime ∧ ¬ r ∣ 3 * m₀ ∧ subgroup_coefficient_ring (F R) fun p v =>
  (∀ M ∈ filtered_action_condition D.n p, mem_and_fixed_by_compatible_automorphisms v (S.C D) M 0) ∧
    (WeightFiltrationSplitting (exists_germ_in_orbit (F R)) v.V p → ∃ δ, AdjointReductionConditions v (S.C D) r (3 * m₀) (o.pr x) 𝔱 (o.mat δ) ∧ FilteredNilpotentSystem o m v.V p δ x)
def binary_lie_comparison_property : Prop := uniform_realization_condition S fun D C M _ o m R => M = 3 → ∀ s K ε (W : extended_lie_algebra.LocalEvaluationField D C s K) ψ l (H : finite_scale_index.multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l) N, extended_lie_algebra.LocalModelCompatibility o m ε W ψ → exists_germ_in_orbit (F R) ≤ K →
  extended_lie_algebra.SelfAdjointLieProjection (extended_lie_algebra.LocalEvaluationField.LocalArithmeticCompatibility.act (W := W) (H := H) (N := N)) ∧ extended_lie_algebra.SelfAdjointLieProjection (extended_lie_algebra.LocalEvaluationField.LocalArithmeticCompatibility.exists_finite_valuation_neighborhood (W := W) (H := H) (N := N))
def number_field_valuation_property : Prop := ∀ D R, HeightGrowthBounds D R → Top.is_admissible_form D → ∃ c ≤ F R, ∀ y k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η → ∃ r : ℕ, 0 < r ∧
  Real.log r ≤ (Module.finrank ℚ k + η + 2) ^ c ∧ ∀ (N q : ℕ) (O : ValuationSubring ℂ) σ u, 0 < N → q.Prime → ¬ q ∣ r →
    (∀ l : ℕ, l.Prime → l ∣ N → ¬ q ∣ l * Nat.card (GL (Fin D.n) (ZMod l))) → O.valuation (q : ℂ) < 1 →
    (∀ a ∈ O, IsAlgebraic ℚ a → O.valuation (σ a - a) < 1) → (∀ a ∈ k, σ a = a) → (S.C D).GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice N (u N) 1

end PolynomialMethods.M
