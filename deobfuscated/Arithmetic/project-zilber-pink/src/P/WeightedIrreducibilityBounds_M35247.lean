import P.NormalizedWeightCoordinates_M71329
import P.PowerSeriesEvaluationCondition_M24435
import P.UniformPolynomialBound_M34645
import P.FieldRangeLeOfRatiosGenerate_M36557
import P.OrthogonalMatrixSplitting_M54230

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open W (valuative_differential_condition bounded_presentation_embedding differential_anticommutes_with_action aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over)
open polynomial_differentiation_condition_1 (FilteredRationalSection Sig_100 Span)
open analytic_matrix_data (RationalAndLocalMatrixData ScaledLaurentMonomialData AnalyticParametrization rational_transform_condition_1 admissible_transform conjugate_point_condition analytic_coordinate_value)

def EventuallyRingHom {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, is_dependent_over_set b (s * x i)
section
variable (F : ℕ → ℕ) (D : IsHypersurfacePresentation) {κ : Type} {r : ℕ}
def FilteredCoefficientConditions (B : ℕ) (y : complex_coordinate_condition D.n ℝ) : Prop := D.complex_matrix_function_condition y ∧ dependent_automorphy_entries ℝ B y
def Val (R : ℕ) (u : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, FilteredCoefficientConditions D B y → EventuallyRingHom (F B) (u y)
def LieStructureConstants (f : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def auxiliary_matrix_minor [Fintype κ] (k : ℕ) (u : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.OrthogonalTripotentDecomposition 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure FilteredSectionBounds (R : ℕ) : Prop where
  sd : HeightGrowthBounds D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), Sig_100 D Γ B → (∀ i, FilteredRationalSection D Γ 1 k (f · i)) → LieStructureConstants D f → n ≤ F B * (k + 1) ^ differential_anticommutes_with_action D
  torsion_vanishing_of_degree_bound : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, Sig_100 D Γ B → FilteredRationalSection D Γ 1 k f → (∀ y, FilteredCoefficientConditions D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, Ari_100 M B → uniform_size_condition D M (F B)
structure BoundedLevelPresentation (B : ℕ) (Γ : Subgroup (matrix_transformation_group D.n)) (k : ℕ) (u : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop where
  sz : Sig_100 D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  exists_valuation_comparison_family : (∀ i, FilteredRationalSection D Γ 1 k (u · i)) ∧ auxiliary_matrix_minor D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, HomogeneousEliminationData (u x) (u x') → ∃ γ ∈ Γ, x' = arithmeticAction_1 γ x
def bounded_field_extension_condition (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, Ari_100 M B → ∃ Γ ≤ D.norm_kronecker_eq_mul M, ∃ k r u, BoundedLevelPresentation (r := r) F D B Γ k u
def ProjectiveThetaUniformization (M w : ℕ) {r : ℕ} (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := LieStructureConstants D η ∧ finite_scale_index.RationalBoxApproximation.DifferentialHeightData D M η w
def BaseChangeCompatibility (P : ∀ (_ _ : ℕ) {r : ℕ}, (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, Ari_100 M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def rational_matrix_point_condition (c : complex_coordinate_condition D.n ℝ) (α : transform_compatible D.n ℚ) : Prop := rational_transform_condition_1 D α ∧ bifiltration_and_deriv_compatibility_of_over α ∈ W.BoundedCentralizerWitness D ∧ aeval_eq_zero_iff_of_prime_relation α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (analytic_matrix_data.intermediate_field_of_polynomial_hypotheses D α).mulVecLin l
def pairing_eq_zero_of_dot_eq_zero (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, Sig_100 D Γ B → FilteredRationalSection D Γ 1 k f → (∀ l y, polynomial_differentiation_condition_1.AffineLieMorphism D (F B) t l → aeval_eq_zero_iff_of_prime_relation l y = y →
    W.GermExpressionBound D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, Ari_100 M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), LieStructureConstants D z → Span D D.X (D.OrthogonalTripotentDecomposition M w) z →
  W.TaggedMatrixPreservation D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), LieStructureConstants D z ∧ Span D D.X (D.OrthogonalTripotentDecomposition M w) z ∧ w' ≤ F B ∧
    is_adjoint_weight_basis.polynomial_family_relation D (D.norm_kronecker_eq_mul M) w' v ∧ ∀ l y, polynomial_differentiation_condition_1.AffineLieMorphism D B' t l → aeval_eq_zero_iff_of_prime_relation l y = y → W.GermExpressionBound D B' y → v y ≠ 0 → EventuallyRingHom (F B') (z y)
def bounded_valuation_extension (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, Ari_100 M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.TaggedMatrixPreservation D M w z (F B) ∧ Val F D B z
def complex_coordinate_families_condition (K : ℂ → Prop) (j : ℕ) (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (f : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def exists_veronese_factorization (a : ℕ) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (y : complex_coordinate_condition D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def valuation_extension_property_28 : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → (∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) ∨
  ∃ D' ι, HeightGrowthBounds D' (F R) ∧ valuative_differential_condition D' ∧ IteratedIdealBounds (F R) ι ∧ bounded_presentation_embedding D D' ι (F R) (F R) ∧ pairing_eq_zero_of_dot_eq_zero F D' (F R)
def intermediate_field_bound_1 : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → (∃ g m, Nonempty (Sym_100.SeparatingFormFamily D.L D.y₀ g m)) → bounded_field_extension_condition F D R
def subfield_valuation_hypothesis_1 : Prop := ∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → FilteredSectionBounds F D R
def theta_number_field_differential_condition : Prop := ∀ D R y, HeightGrowthBounds D R → W.GermExpressionBound D R y → (∃ γ ∈ D.norm_kronecker_eq_mul 3, FilteredCoefficientConditions D (F R) (arithmeticAction_1 γ y)) ∧
  ∀ α, D.OrderedFamilyIso D α → IteratedIdealBounds R α → IteratedIdealBounds R α⁻¹ → W.GermExpressionBound D (F R) (aeval_eq_zero_iff_of_prime_relation α y)
def weighted_valuation_extension_condition_2 : Prop := ∀ D R, HeightGrowthBounds D R → ∃ (m : ℕ) (E : Fin m → IsHypersurfacePresentation) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, HeightGrowthBounds (E j) (F R) ∧ valuative_differential_condition (E j) ∧ IteratedIdealBounds (F R) (π j) ∧ IteratedIdealBounds (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, aeval_eq_zero_iff_of_prime_relation (ι j * π j) y = y

def intermediate_valuation_condition_3 : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.compatible_level_coordinates X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def square_corner_polynomial_hypothesis : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → bounded_automorphy_condition R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → dependent_automorphy_entries ℂ (A 15 R) x
def intermediate_field_elimination_condition_1 : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def valuation_field_condition_29 : Prop := ∀ (D : IsHypersurfacePresentation) Γ Y k r (a b : _ → Fin r → ℂ), Sig_100 D Γ Y → (∀ i, FilteredRationalSection D Γ 1 k (a · i) ∧ FilteredRationalSection D Γ 1 k (b · i)) → auxiliary_matrix_minor D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def ratio_multiplier_intermediate_valuation_condition : Prop := ∀ G (D : IsHypersurfacePresentation) B Γ k r (u : _ → Fin r → ℂ) j f, BoundedLevelPresentation G D B Γ k u → FilteredRationalSection D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def iterated_ideal_inverse_bounds_condition : Prop := ∀ D R c, HeightGrowthBounds D R → FilteredCoefficientConditions D R c → ∃ α, IteratedIdealBounds (F R) α ∧ IteratedIdealBounds (F R) α⁻¹ ∧ rational_matrix_point_condition D c α

def indexed_derivation_family_condition (P : ∀ D : IsHypersurfacePresentation, ℕ → Prop) : Prop := ∀ D R, FilteredSectionBounds F D R → P D R
def prime_power_valuation_comparison : Prop := indexed_derivation_family_condition F fun D R => pairing_eq_zero_of_dot_eq_zero F D R → bounded_valuation_extension (mem_succ_of_bounded_iteration F) D R
def measure_continuity_condition_5 : Prop := ∀ D D' ι R, HeightGrowthBounds D R → HeightGrowthBounds D' R → valuative_differential_condition D → valuative_differential_condition D' → IteratedIdealBounds R ι → bounded_presentation_embedding D D' ι R R → bounded_valuation_extension F D' R → bounded_field_extension_condition (mem_succ_of_bounded_iteration F) D R
def intermediate_field_valuation_condition_22 : Prop := weighted_valuation_extension_condition_2 F → valuation_reduction_principle F → (∀ D R, HeightGrowthBounds D R → valuative_differential_condition D → FilteredSectionBounds F D R ∧ bounded_field_extension_condition F D R) → ∀ D R, HeightGrowthBounds D R → FilteredSectionBounds (mem_succ_of_bounded_iteration F) D R ∧ bounded_field_extension_condition (mem_succ_of_bounded_iteration F) D R
def annihilator_analytic_continuation : Prop := indexed_derivation_family_condition F fun D R => bounded_field_extension_condition F D R → BaseChangeCompatibility (mem_succ_of_bounded_iteration F) D (ProjectiveThetaUniformization D) R
def equivariant_valuation_condition : Prop := indexed_derivation_family_condition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), Ari_100 M B → w + r + j + s ≤ B → ProjectiveThetaUniformization D M w η →
  Val F D B η → (∀ i, D.OrthogonalTripotentDecomposition M (w * j) (f · i)) → auxiliary_matrix_minor D (w * j) f → Val F D B f → complex_coordinate_families_condition D (is_dependent_over_set (mem_succ_of_bounded_iteration F B)) j η f
def analytic_regularity_3 : Prop := indexed_derivation_family_condition F fun D R => BaseChangeCompatibility F D (ProjectiveThetaUniformization D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, Ari_100 M B → w + r ≤ B → ProjectiveThetaUniformization D M w η →
  Val F D B η → W.AnalyticParametrization D β → complex_coordinate_families_condition D (is_dependent_over_set (mem_succ_of_bounded_iteration F B)) (w * (differential_anticommutes_with_action D + 1) + 1) η fun y I => W.exists_auxiliary_polynomial_degree_bound D β (fun x => η x ∘ I) y ^ w
def intermediate_valuation_bound_3 : Prop := ∀ (D : IsHypersurfacePresentation) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → ProjectiveThetaUniformization D M w η →
  (∀ i ∈ T, analytic_on_complex_ball.has_normalized_inverse_data D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def valuation_restriction_condition_47 : Prop := indexed_derivation_family_condition F fun D R => BaseChangeCompatibility F D (ProjectiveThetaUniformization D) R → BaseChangeCompatibility (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F)) D AnalyticParametrization R

def field_tower_derivation_property (P : ∀ (D D' : IsHypersurfacePresentation) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : complex_coordinate_condition D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, HeightGrowthBounds D R → HeightGrowthBounds D' R → Ari_100 M' R → IteratedIdealBounds R α → dependent_automorphy_entries ℝ R z → ThetaOrbitSeparation D D' α z → P D D' α z M' R
def algebraic_dependence_condition_2 : Prop := field_tower_derivation_property fun D D' α z M' R => ∃ Γ, Sig_100 D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.norm_kronecker_eq_mul M', arithmeticAction_1 γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, aeval_eq_zero_iff_of_prime_relation (inv_height_bound_iff_mul_mem γ' * α - α * inv_height_bound_iff_mul_mem γ) (ad D.L ℝ y *ᵥ x) = 0
def valuation_field_descent_1 : Prop := field_tower_derivation_property fun D D' α z M' R => ∃ Γ q k G, Sig_100 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.DifferentiablePointGerm G ∧
  ∀ w f, D'.OrthogonalTripotentDecomposition M' (q * w) f → FilteredRationalSection D Γ 1 (k * w) fun y => G y ^ w * f (exists_positive_trace_ratio α *ᵥ y + z)
def graded_vanishing_filtration_bound_1 : Prop := valuation_field_descent_1 F → field_tower_derivation_property fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), FilteredSectionBounds F D R → Ari_100 M R →
  w + r + w' + r' ≤ R → AnalyticParametrization M w θ → AnalyticParametrization M' w' θ' → Val F D R θ → Val F D' R θ' → bounded_automorphy_condition (mem_succ_of_bounded_iteration F R) (joint_value_condition D.X θ fun y => θ' (exists_positive_trace_ratio α *ᵥ y + z))

def signed_level_compact_cover_criterion : Prop := ∀ (D : IsHypersurfacePresentation) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → AnalyticParametrization M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, HomogeneousEliminationData (θ x) p
def conjugate_coordinate_condition_1 {D : IsHypersurfacePresentation} {κ : Type} (σ : ℂ ≃+* ℂ) (η : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, HomogeneousEliminationData (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, HomogeneousEliminationData (σ ∘ η x) (η y)
def valuation_extension_condition_219 : Prop := analytic_matrix_data.holds_in_bounded_towers fun {D} K k {_} θ => ∀ (c : RationalAndLocalMatrixData D) θ' S, analytic_matrix_data.NumberFieldGenerationBounds D S → IsPreconnected S → c.y' ∈ S → K.theta_pair_condition c k θ θ' → conjugate_coordinate_condition_1 c.σ θ →
  (∀ x ∈ S, (∀ i, analytic_matrix_data.analytic_at_point D (θ' · i) x) ∧ (∃ y ∈ D.X, HomogeneousEliminationData (θ' x) (θ y)) ∧ ∃ I : _ → _, fib_100.exists_auxiliary_polynomial_degree_bound K.toHomogeneousConePresentation (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, HomogeneousEliminationData (θ' x) (c.σ ∘ θ y) → ∃ d : RationalAndLocalMatrixData D, d.y = y ∧ analytic_matrix_data.EtaleSolution K k θ θ' c.σ x d
def number_field_mv_polynomial_condition : Prop := analytic_matrix_data.holds_in_bounded_towers fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.complex_matrix_function_condition D.y₀ → rational_matrix_point_condition D D.y₀ α → admissible_transform D e → 0 < N →
  3 ∣ N → AnalyticParametrization N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → HomogeneousEliminationData (σ ∘ η D.y₀) (η D.y₀) →
  conjugate_coordinate_condition_1 σ η → complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a θ) →
  complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a (analytic_coordinate_value D α k θ)) → conjugate_point_condition σ fun c => K.theta_pair_condition c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.theta_pair_condition c (k * a) η (t • η)
structure OrthogonalMatrixSplitting (D : IsHypersurfacePresentation) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, complex_coordinate_condition D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AnalyticParametrization M (w M) (η M)
def PairedRepresentationBounds {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (Y : OrthogonalMatrixSplitting D) (N : ℕ) (c : RationalAndLocalMatrixData D) : Prop := K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ i, K.J c (Y.w M) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i)) (t • analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i))
def WeightedIrreducibilityBounds {D : IsHypersurfacePresentation} (Y : OrthogonalMatrixSplitting D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, Ari_100 M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def ThetaLevelHypotheses (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, is_dependent_over_set b z → σ z = z
def valued_field_embedding_property : Prop := indexed_derivation_family_condition F fun D R => D.complex_matrix_function_condition D.y₀ → BaseChangeCompatibility F D AnalyticParametrization R → ∀ K Y, WeightedIrreducibilityBounds F Y R → ∀ B ≥ R, ∀ N, Ari_100 N B → ∀ σ, ThetaLevelHypotheses (mem_succ_of_bounded_iteration (mem_succ_of_bounded_iteration F) B) σ → conjugate_point_condition σ (PairedRepresentationBounds (D := D) K Y N)
def small_integral_dedekind_field_condition : Prop := indexed_derivation_family_condition F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, Ari_100 N B → ∀ σ, ThetaLevelHypotheses (F B) σ → conjugate_point_condition σ (PairedRepresentationBounds (D := D) K Y N)) → ∃ C : D.LevelIndexedCoordinateFamily,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, Ari_100 M B → is_dependent_over_set (mem_succ_of_bounded_iteration F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def intermediate_field_compatibility_4 : Prop := ∀ (D : IsHypersurfacePresentation) c (h : c ∈ homogeneous_system_of_integral_extension D.L) (C : LevelIndexedCoordinateFamily ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.LevelIndexedCoordinateFamily) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, HomogeneousEliminationData (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, AnalyticParametrization M k (C.θ M) → AnalyticParametrization M k (C'.θ M)
def polynomial_filtration_condition_2 : Prop := GradedFractionGenerators F → valuation_extension_property_28 F → intermediate_field_bound_1 F → subfield_valuation_hypothesis_1 F → weighted_valuation_extension_condition_2 F → valuation_reduction_principle F → valuation_field_descent_1 F → (∀ G, GradedFractionGenerators G → F ≤ G → prime_power_valuation_comparison G ∧ measure_continuity_condition_5 G ∧ intermediate_field_valuation_condition_22 G ∧ annihilator_analytic_continuation G ∧ valuation_restriction_condition_47 G ∧ graded_vanishing_filtration_bound_1 G ∧
  valued_field_embedding_property G ∧ small_integral_dedekind_field_condition G) → intermediate_field_compatibility_4 → intermediate_field_valuation_extension_condition_2 (mem_succ_of_bounded_iteration^[20] F)
def exists_compatible_level_operators : Prop := ∀ (D : IsHypersurfacePresentation) R M w r (θ : _ → Fin r → ℂ) β h_loc_4676, HeightGrowthBounds D R → Ari_100 M R → w + r ≤ R → AnalyticParametrization M w θ → W.AnalyticParametrization D β → is_dependent_over_set R h_loc_4676 → bounded_automorphy_condition R (joint_value_condition D.X θ θ) →
  complex_coordinate_families_condition D (is_dependent_over_set R) (w * (differential_anticommutes_with_action D + 1) + 1) θ (fun y I => W.exists_auxiliary_polynomial_degree_bound D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    ProjectiveImageCriterion D.L D.y₀ ϑ M (A 20 R) ζ ∧ h_loc_4676 ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, ZeroFreePolydisc (A 1 R) (P i)) ∧
      ∀ y B, IntegralDifferentialBasis D.L D.y₀ y B → HomogeneousEliminationData (fun i => eval (θ y) (P i)) (ϑ · B)

end PolynomialMethods.AdjointGeneratingTriple
