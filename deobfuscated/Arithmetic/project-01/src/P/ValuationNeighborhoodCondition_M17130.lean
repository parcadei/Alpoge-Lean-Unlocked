import P.ExistsBoundedAnnihilatorOfAeval_M17741
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def valuation_extension_condition_22 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (K : Subfield ℂ), Countable K →
  (∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → ∀ p ∈ X, ∃ p', F.FilteredMatrixExpansion X θ σ p p') → F.ideal_locus_condition θ K X
def finite_equations_for_tangent_minor_image : Prop := ∀ g M, Ari_100 g M → ∀ c₀ : FiniteRelationWitnesses g M, ∃ 𝓔 : Finset (MvPolynomial (Option (FiniteRelationWitnesses g M)) ℤ),
  (∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → ∀ f ∈ 𝓔,
    MvPolynomial.aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim (ex (1 / (8 * M ^ 2))) (tangent_minor_cross_identity M c₀ τ)) f = 0) ∧
  ∀ x : FiniteRelationWitnesses g M → ℂ, (∀ f ∈ 𝓔, MvPolynomial.aeval (fun o : Option (FiniteRelationWitnesses g M) => o.elim (ex (1 / (8 * M ^ 2))) x) f = 0) →
    (∃ T, finite_witness_condition T ∧ ∀ c ∈ T, x c ≠ 0) → ∃ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 ∧ tangent_minor_cross_identity M c₀ τ = x
def siegel_family_number_field_valuation_condition : Prop := ∀ m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Y Z : ℕ) (T : σ → L) ξ ev N,
  ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ Y → X ≤ Y → Y ^ c ≤ Z → ∀ f : MvPolynomial (Fin m) ℤ, ClosedProjectiveEmbedding f Y (2 ^ Y) →
    MvPolynomial.aeval S f = 0 → MvPolynomial.aeval ξ f = 0
def union_intersection_density_bound : Prop := ∀ g M m : ℕ, ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (S : Fin m → ℂ) (X Z : ℕ) (T : σ → L) ξ ev N
  (I : PairedCoordinateIndices g M m) t, ProjectiveImageCriterion S X Z T ξ ev N → 2 ≤ X → X ^ c ≤ Z → Is I X S t → Is I X ξ t
def valuation_restriction_neighborhood_condition : Prop := ∀ n q : ℕ, ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (κ : Type) [Fintype κ] (b : κ → L) (N : κ → ℕ) (e : κ → ℕ) (Y : ℕ), Fintype.card κ ≤ q → 2 ≤ Y →
  (∀ k, 0 < N k ∧ finite_place_sum T (N k * T 0 ^ e k * b k) Y (2 ^ Y) ∧ scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (b k) ≤ Y) →
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (a : ℕ) (Q : holds_for_admissible_forms.BlockNormalFormConditions (Option (Fin n)) κ), ¬ MvPolynomial.X 0 ∣ J ∧
    ClosedProjectiveEmbedding J (Y ^ c) (2 ^ Y ^ c) ∧ Q.h = complexify_polynomial_1 (rename_option_variables J) ^ (a + 1) ∧ (∀ k, (Q.P k).natDegree ≤ Y) ∧
    (∀ (φ : divisor_section_space_1 T →+* ℂ) k (y : ℂ), N k * val φ (T 0) ^ e k * y = val φ (N k * T 0 ^ e k * b k) →
      holds_for_admissible_forms.residue_weighted_subobject (Q.P k) (bounded_weighted_family_estimate fun i => val φ (T i)) y = 0) ∧
    ∀ (σ : L ≃ₐ[matrix_submodule T] L) k, σ (b k) ≠ b k → ∃ x ∈ divisor_section_space_1 T, ∃ i : ℕ, (σ (b k) - b k) * x = (T 0 * eval_int_mv_polynomial T J) ^ i
def intermediate_field_valuation_bound_7 : Prop := ∀ (σ κ : Type) [Fintype σ] [Fintype κ] (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T →
  ∀ (ξ : κ → L) (φ₀ : divisor_section_space_1 T →+* ℂ), (∀ k, ξ k ∈ divisor_section_space_1 T) → ∀ W ∈ 𝓝 fun k => val φ₀ (ξ k),
    ∀ᶠ w in 𝓝 fun i => val φ₀ (T i), ∃ φ : divisor_section_space_1 T →+* ℂ, (∀ i, val φ (T i) = w i) ∧ (fun k => val φ (ξ k)) ∈ W
def matrix_growth_condition_1 : Prop := ∀ g M m n, Ari_100 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z
  (T : Fin (n + 1) → L) ξ ev N, ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ,
    AuxiliaryPolynomialBounds I c₀ T ξ (X ^ c) J 𝒮 Γ ρ ∧ ∃ p ∈ 𝒮, p.1 = bounded_weighted_family_estimate (fun i => val ev (T i)) ∧ affine_height_le_of_pullback_vanishes p.2 = τ ∧ homogeneous_quotient_span_eq_iff p.2 = τ' ∧ p.2.2 = S
def radius_degree_condition : Prop := ∀ g M m n, Ari_100 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N Y J 𝒮 Γ ρ,
  ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → X ≤ Y → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → conjugate_point_bound c Y 𝒮
def bounded_intermediate_field_generators : Prop := ∀ g M m n, 16 ∣ M → 0 < M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition_1 g L), ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → Odd l → G.AffineRelationSystem I c₀ l ξ →
  (∀ k, G.ζ k ∈ mem_valuation_subring_of_over T) ∧ (∀ a, 2 ^ g * N * G.U a ∈ mem_valuation_subring_of_over T ∧ 2 ^ g * N * G.U' a ∈ mem_valuation_subring_of_over T) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → L), Fintype.card κ ≤ (X + l) ^ c ∧
    G.K T ξ = IntermediateField.adjoin (matrix_submodule T) (Set.range x) ∧ ∀ i, finite_place_sum T (x i) (X ^ c) (2 ^ X ^ c)
def cross_ratio_specialization {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition_1 g L) (c₀ : FiniteRelationWitnesses g M) (l : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (φ : L → ℂ) (p : cross_ratios_in_subfield g n m) : Prop :=
  p.1 = bounded_weighted_family_estimate (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.witt_lift_compatibility_1 c₀ l φ (affine_height_le_of_pullback_vanishes p.2) (homogeneous_quotient_span_eq_iff p.2)
def valuative_field_condition_2 : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ divisor_section_space_1 T) → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → Odd l → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 →
  ∃ G : GeneralPosition_1 g L, G.AffineRelationSystem I c₀ l ξ ∧ cross_ratio_specialization G c₀ l T ξ G.j p₀ ∧ (∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) ∧
    ∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧
      cross_ratio_specialization G c₀ l T ξ (fun a => G.j (σ a)) p
def stabilizer_index_and_conjugate_bounds : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition_1 g L),
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ divisor_section_space_1 T) → (∀ a, G.U a ∈ divisor_section_space_1 T ∧ G.U' a ∈ divisor_section_space_1 T) → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ →
  0 < l → G.AffineRelationSystem I c₀ l ξ → (∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, cross_ratio_specialization G c₀ l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) →
  ∀ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, cross_ratio_specialization G c₀ l T ξ (fun a => G.j (σ a)) p
open Classical in
def valuation_extension_neighborhood_hypothesis : Prop := ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin (n + 1) → L), IsTranscendenceBasis ℚ T →
  ∀ (E : IntermediateField (matrix_submodule T) L) [FiniteDimensional (matrix_submodule T) E] (O : ValuationSubring L) (I₀ : Finset (E →ₐ[matrix_submodule T] L)),
  scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) O →
  (∀ ι, ι ∈ I₀ ↔ ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization E σ) →
  (∀ ι : E →ₐ[matrix_submodule T] L, ∃ ι₀ ∈ I₀, ∀ a, ι a ∈ O ↔ ι₀ a ∈ O) ∧
  ∀ B, IsSaturated_1 O B → B.card * I₀.card = (B ∩ I₀).card * Module.finrank (matrix_submodule T) E
def complex_neighborhood_condition {d : Type} (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ) : Prop := AnalyticOnNhd ℂ f matrix_point_compatibility ∧
  ∃ P : Polynomial (MvPolynomial (Option d) ℚ), P.Monic ∧ ∀ u ∈ matrix_point_compatibility,
    P.eval₂ (MvPolynomial.aeval (difference_eq_sum_self_pairings r y u) : MvPolynomial (Option d) ℚ →ₐ[ℚ] ℂ).toRingHom (f u) = 0
def rational_growth_condition (f : ℂ → ℂ) (ρ : ℚ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun u => f u / ex (ρ * u)) (comap im atTop) (𝓝 c)
def valued_intermediate_field_condition_1 : Prop := ∀ (d : Type) [Fintype d] (r : ℝ) (y : d → ℂ) (f : ℂ → ℂ), complex_neighborhood_condition r y f → (∃ u ∈ matrix_point_compatibility, f u ≠ 0) →
  ∃ ρ : ℚ, 0 ≤ ρ ∧ rational_growth_condition f ρ
def neighborhood_valuation_extension_condition : Prop := ∀ (n : ℕ) (r : ℝ) (y : Fin n → ℂ), 0 < r → AlgebraicIndependent ℚ y → ∃ u₀,
  AlgebraicIndependent ℚ (difference_eq_sum_self_pairings r y u₀) ∧ ∃ O : ValuationSubring ℂ,
    scalar_extension_condition_1.Over (eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i)) (MvPolynomial.X 0) O ∧ u₀ ∈ matrix_point_compatibility ∧
    (∀ f, complex_neighborhood_condition r y f → f u₀ = 0 → ∀ u ∈ matrix_point_compatibility, f u = 0) ∧ ∀ f f' ρ ρ', complex_neighborhood_condition r y f → complex_neighborhood_condition r y f' → rational_growth_condition f ρ → rational_growth_condition f' ρ' →
      (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def valuation_extension_condition_9 : Prop := ∀ g M, Ari_100 g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : FiniteRelationWitnesses g M), ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 →
  σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)) → (∀ c, σ (tangent_minor_cross_identity M c₀ τ c) = tangent_minor_cross_identity M c₀ τ' c) →
  ∃ u, GaloisLevelCompatibility σ τ τ' u ∧ congruent_at_prime (2 * M) (u (2 * M)) 1 ∧ ∃ k : ℕ, ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
    σ (bounded_doubled_coordinates l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * bounded_doubled_coordinates l c₀ τ' (u N *ᵥ a)
def height_bound_condition_3 : Prop := ∀ g M m n, Ari_100 g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ S X Z (T : Fin (n + 1) → L) ξ ev N
  (l : ℕ) (G : GeneralPosition_1 g L), ProjectiveImageCriterion (F := ℂ) S X Z T ξ ev N → 2 ≤ X → 0 < l → G.AffineRelationSystem I c₀ l ξ →
  FiniteDimensional (matrix_submodule T) (G.K T ξ) ∧ Module.finrank (matrix_submodule T) (G.K T ξ) ≤ (X + l) ^ c
def subfield_valuation_hypothesis : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  Y J 𝒮 Γ ρ (l : ℕ) (G : GeneralPosition_1 g L), ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → l.Prime → Odd l →
  G.AffineRelationSystem I c₀ l ξ → FilteredValuationUnit T (G.K T ξ) (T 0 * MvPolynomial.aeval T J)
def valuation_extension_neighborhood_principle : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ (T : Fin (n + 1) → L) ξ Y J 𝒮 Γ ρ r y β,
  IsTranscendenceBasis ℚ T → (∀ i, ξ i ∈ divisor_section_space_1 T) → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → PolynomialIdentityWitness 𝒮 r y β →
  (∀ i, complex_neighborhood_condition r y fun u => (β u).2 i) ∧ ∀ l : ℕ, 0 < l → ∀ a,
    complex_neighborhood_condition r y (fun u => bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes (β u)) a) ∧ complex_neighborhood_condition r y fun u => bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff (β u)) a
def paired_orbit_test_and_nontriviality : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N
  (Y : ℕ) J 𝒮 Γ ρ r y k β eve_101 R, ModularDivisibilityData I c₀ t τ τ' S X Z T ξ ev N → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ →
  PairedOrbitFiltration (complexify_polynomial_1 (rename_option_variables J)) 𝒮 Γ ρ Y r y k β eve_101 R → ∀ i, (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) →
  (t.isLeft → ∃ κ ∈ trace_span_of_paired_scalars g M, congruent_at_prime 32 κ.1 1 ∧ ∃ b, number_field_evaluation_estimate M (sym b) c₀ ≠ 0 ∧ TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧
    TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates κ b)) ∧ (t.isRight → ρ false (R i) ≠ 1)
def group_image_intersection_density_bound : Prop := ∀ (G Ω : Type) [Group G] [Finite Ω] (π : G → Ω) (lam : G → Prop) (B : Set Ω) (K c : ℕ)
  (H : Subgroup G) [H.Normal] [H.FiniteIndex], (∀ a b x, π a = π b → π (x * a) = π (x * b)) →
  (∀ a, ∀ h ∈ H, π (h * a) = π a) → (∀ a, π a ∈ B → lam a) → IsFractionFieldImage K c lam →
  (B ∩ Set.range π).ncard * K ≤ c * (Set.range π).ncard
def intermediate_valuation_condition_50 : Prop := ∀ g M, Ari_100 g M → ∀ (c₀ : FiniteRelationWitnesses g M) (τ : ℂ → WittCoordinateLift g) (z : ℂ → ℂ) (R : GermExpressionBound g) (e l : ℕ) (s₀ : ℚ) (N : upper_half_plane_relation g ℤ)
  (s : ℤ), l.Prime → M < l → 0 < e → R ∈ trace_span_of_paired_scalars g M → congruent_at_prime 4 R.1 1 → (R.1 - 1) * (R.1 - 1) = 0 → PlaceSpecialization (R.1 - 1) →
  (∀ u ∈ matrix_point_compatibility, τ u ∈ exi_130 g ∧ number_field_evaluation_estimate M (τ u) c₀ ≠ 0 ∧ τ (u + e) = arithmeticAction_1 R.1 (τ u) ∧ z (u + e) = z u) →
  rational_growth_condition z s₀ → Isr_100 l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) →
  (∀ a, ∃ (η : IntegralLieBracketBasis g) (D k : ℕ) (q : ℚ), 0 < D ∧ rational_growth_condition (fun u => bounded_doubled_coordinates l c₀ (τ u) ((4 : ℤ) • a + (2 * l : ℤ) • η)) q ∧
    D * q = k * s₀ ∧ integral_transform_congruence l N s a D k) → ∃ b : ℤ, Isr_100 l (s • (R.1 - 1) - b • N)
def valuative_descent_condition : Prop := ∀ g (y : power_series_order_ideal g → ℚ), AnalyticOnNhd ℂ (fun v : invariant_forms_submodule g => exists_rational_intertwiner_of_weight_vanishing (sym v) y) (holds_for_admissible_forms.weight_submonoid g)
def complex_tuple_arithmetic_condition : Prop := ∀ g M, Ari_100 g M → ∀ (c₀ : FiniteRelationWitnesses g M) (γ : GermExpressionBound g), γ ∈ trace_span_of_paired_scalars g M → congruent_at_prime 4 γ.1 1 → congruent_at_prime (2 * M) γ.1 1 ∧
  ∃ k : ℕ, ∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ c₀ ≠ 0 → number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) c₀ ≠ 0 ∧ tangent_minor_cross_identity M c₀ (arithmeticAction_1 γ.1 τ) = tangent_minor_cross_identity M c₀ τ ∧
    ∀ l : ℕ, 0 < l → (∀ a, bounded_doubled_coordinates l c₀ τ a = ex (1 / (8 * M ^ 2)) ^ k * bounded_doubled_coordinates l c₀ (arithmeticAction_1 γ.1 τ) (γ.1 *ᵥ a)) ∧
      (congruent_at_prime (32 * l ^ 2 * M ^ 2) γ.1 1 → bounded_doubled_coordinates l c₀ (arithmeticAction_1 γ.1 τ) = bounded_doubled_coordinates l c₀ τ)
def valuation_conditions_comap_iff : Prop := ∀ g M (E F : Type) [Field E] [Field F] (ι : E →+* F) (O : ValuationSubring F) l v v' (ω z : E)
  (U U' : IntegralLieBracketBasis g → E) (t : SelfAdjointLieProjection g M), ((O.comap ι).valuation z < 1 ↔ O.valuation (ι z) < 1) ∧
  (uni_109 ω U U' (O.comap ι) ↔ uni_109 (ι ω) (ι ∘ U) (ι ∘ U') O) ∧
  (int_102 l v v' ω z U U' (O.comap ι) t ↔ int_102 l v v' (ι ω) (ι z) (ι ∘ U) (ι ∘ U') O t)
def valuation_neighborhood_condition {n : ℕ} (r : ℝ) (y : Fin n → ℂ) (u₀ : ℂ) (O : ValuationSubring ℂ) : Prop := u₀ ∈ matrix_point_compatibility ∧
  (∀ f, complex_neighborhood_condition r y f → f u₀ = 0 → ∀ u ∈ matrix_point_compatibility, f u = 0) ∧ ∀ f f' ρ ρ', complex_neighborhood_condition r y f → complex_neighborhood_condition r y f' → rational_growth_condition f ρ → rational_growth_condition f' ρ' →
    (O.valuation (f u₀) ≤ O.valuation (f' u₀) ↔ ρ' ≤ ρ)
def lam {g M : ℕ} {Γ : Type} [Group Γ] (ρ : Bool → Γ →* GermExpressionBound g) (l : ℕ) (v v' : HomogeneousDerivationPolynomial g ℤ) (κ : GermExpressionBound g) (R : Γ) (γ : Γ) :
    SelfAdjointLieProjection g M → Prop
  | .inl _ => Isr_100 l (germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * germ_derivation_polynomial (ρ true γ * κ * (ρ false γ)⁻¹))
  | .inr _ => Isr_100 l (is_term_add ((ρ false (γ * R * γ⁻¹)).1 - 1) * v - v * is_term_add ((ρ false (γ * R * γ⁻¹)).1 - 1))
def intermediate_valuation_hypothesis_4 : Prop := ∀ g M m n, Ari_100 g M → ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : PairedCoordinateIndices g M m) c₀ t X (T : Fin (n + 1) → L) ξ
  (Y : ℕ) J 𝒮 (Γ : Subgroup (GermExpressionBound (g + g))) ρ r y β (e l : ℕ) (R γ : Γ) (κ : GermExpressionBound g) u₀ O v v', IsTranscendenceBasis ℚ T →
  (∀ i, ξ i ∈ divisor_section_space_1 T) → Is I X ξ t → ξ I.z ≠ 0 → AuxiliaryPolynomialBounds I c₀ T ξ Y J 𝒮 Γ ρ → PolynomialIdentityWitness 𝒮 r y β → valuation_neighborhood_condition r y u₀ O →
  (β u₀).2 I.z ≠ 0 → l.Prime → M < l → 0 < e → (∀ u ∈ matrix_point_compatibility, β (u + e) = exists_rational_matrix_polynomials R.1 (β u)) →
  ((ρ false R).1 - 1) * ((ρ false R).1 - 1) = 0 → PlaceSpecialization ((ρ false R).1 - 1) →
  (t.isLeft → κ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 32 κ.1 1 ∧ ∃ b, number_field_evaluation_estimate M (sym b) c₀ ≠ 0 ∧ TwoPointTestFunction (fun u => invariant_form_block false (β u).1) b ∧
    TwoPointTestFunction (fun u => invariant_form_block true (β u).1) (act_on_analytic_coordinates κ b)) →
  (t.isLeft → uni_109 ((β u₀).2 I.ζ) (bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes (exists_rational_matrix_polynomials γ.1 (β u₀)))) (bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff (exists_rational_matrix_polynomials γ.1 (β u₀)))) O) ∧
  (int_102 l v v' ((β u₀).2 I.ζ) ((β u₀).2 I.z) (bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes (exists_rational_matrix_polynomials γ.1 (β u₀)))) (bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff (exists_rational_matrix_polynomials γ.1 (β u₀)))) O t →
    lam ρ l v v' κ R γ t)
def density_bound_on_disjoint_union : Prop := ∀ (Ω : Type) [Finite Ω] (k K c : ℕ) (A : Fin k → Set Ω) (B : Set Ω),
  (∀ i i', A i = A i' ∨ Disjoint (A i) (A i')) → (∀ i, (B ∩ A i).ncard * K ≤ c * (A i).ncard) →
  (B ∩ ⋃ i, A i).ncard * K ≤ c * (⋃ i, A i).ncard
end SiegelGeometry.weighted_degree_sequence_condition
