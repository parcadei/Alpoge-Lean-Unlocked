import P.DerivationFrameBaseChange_M19365
import P.DerivationEmbeddingInvariance_M42459
import P.ExistsAuxiliaryOfOrbitApproximation_M55780
import P.AbelianEmbeddingCondition_M15994
import P.EquivariantVectorCovectorFamily_M40813
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1
open CategoryTheory AlgebraicGeometry int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module Additive NumberField
open w_arith.AbelianHeights_1 (AbelianVariety_1 AffineFunctionFieldModel)
open w_arith.AbelianHeights_1.AbelianVariety_1 (sectionValue_1)
def derivation_cut_out_in_weight_bound : Prop := derivation_bound_principle fun {h _} _ x _ _ => CutOutInWeight_1 (NumberFieldEmbeddings_1.polynomial_level_bound h 4) x
def matrix_height_bound_of_graded_vanishing : Prop := DifferentialWeierstrassCoordinates fun _ W ε θ => ∀ R H, 0 < R → Even R → GradedVanishingFiltration (exists_homogeneous_polynomial_over_algebra 4 ε θ) H → w_arith.AbelianHeights_1.Dual.theta_coordinate_height_bound W R (2 * H)
variable {K : Ground_1} {A : AbelianVariety_1 K} {m : ℕ}
abbrev measure_estimate_of_continuous_graph (A : AbelianVariety_1 K) : Abe_100 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
abbrev TranslatedThresholdFamily (A : AbelianVariety_1 K) : Type := PairedCoreHypotheses.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)
abbrev period_endomorphism_algebra (A : AbelianVariety_1 K) : Type := A.toOver ⟶ A.toOver
abbrev SeparatingLevelCoordinates (g h : ℕ) : Type := auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)
abbrev bounded_field_relation (h : ℕ) : Type := V (Fin h) ⧸ BranchedFiberData h
def up (A : AbelianVariety_1 K) : cartier_image_condition A →+ TranslatedThresholdFamily A := PairedCoreHypotheses.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) (i := RingHom.id K) (algebraMap K Q) (RingHom.comp_id _)
def exists_independent_descent {k : LevelFieldConditions} (l : K ≤ k) (s : Q ≃ₐ[k] Q) : compatible_group_actions K := ⟨s.toRingEquiv, fun z m => s.commutes ⟨z, l m⟩⟩
def SeparatingLiftFamily (c : ProjectiveCoordinateCover A m) (y : TranslatedThresholdFamily A → Fin m → Q) : Prop := ∀ P : TranslatedThresholdFamily A, ∃ j, point_lies_in_open (A := A) (i := algebraMap K Q) P (c.U j) ∧
  y P = fun i => sectionValue_1 P.derivation_compatibility_of_realizations _ (c.s j i)
def push (f : A.toOver ⟶ A.toOver) (P : TranslatedThresholdFamily A) : TranslatedThresholdFamily A := ofMul (P.hom ≫ f)
def GradedFractionGenerators {e : Q →+* ℂ} {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e) (Λ : AddSubgroup (Fin g → ℂ))
    (u : AddSubgroup ((Fin g → ℂ) × TranslatedThresholdFamily A)) : Prop := (∀ a, eve_101 Ω a ∈ Λ ↔ j a = 0) ∧
  ∀ a P, (eve_101 Ω a, P) ∈ u ↔ j a = PairedCoreHypotheses.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl P
structure TaggedMatrixPreservation (c : ProjectiveCoordinateCover A m) (e : Q →+* ℂ) (y : TranslatedThresholdFamily A → Fin m → Q) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
    (j : V (Fin A.dim) →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e) (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × TranslatedThresholdFamily A)) : Prop where
  scalar_tower_polynomial_comparison : SeparatingLiftFamily c y
  tr : PeriodUniformization (measure_estimate_of_continuous_graph A) Ω j
  transfer_invariant_valuation_predicate : GradedFractionGenerators Ω j Λ u
  base : Base Λ u
  exists_rational_intertwiner_of_weight_vanishing : ∃ H ϑ, ThetaTransformationLaw Λ H ϑ ∧ (∀ a b, (weighted_product_bound H (eve_101 Ω a) (eve_101 Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧
    (∀ z P, (z, P) ∈ u → ∃ κ : ℂ, ϑ z = κ • (e ∘ y P)) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
    ∀ z (κ : ℂ) η, ϑ z = κ • (e ∘ η) → ∃ P, (z, P) ∈ u
def RelationTerm (P : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ}, ProjectiveCoordinateCover A m → Prop) : Prop :=
  ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (m : ℕ) (c : ProjectiveCoordinateCover A m), P c
def dedekind_number_field_condition_21 : Prop := RelationTerm fun {K _ A _} c => (∃ y, SeparatingLiftFamily c y) ∧ Function.Injective (up A) ∧ ∀ y, SeparatingLiftFamily c y → (∀ P, y P ≠ 0) ∧
  (∀ P P', HomogeneousEliminationData (y P) (y P') → P = P') ∧ (∀ (s : compatible_group_actions K) P, HomogeneousEliminationData (y (s • P)) (s.1 ∘ y P)) ∧ (∀ P, ht (y (up A P)) = c.height_1 P) ∧
  ∀ S : Set (cartier_image_condition A), (∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, point_lies_in_open P O) → ∀ P, P ∈ is_algebraic_of_mem_adjoin_1 y (up A '' S)
def dedekind_arithmetic_condition_23 : Prop := RelationTerm fun c => ∀ e, ∃ y Ω j Λ u, TaggedMatrixPreservation c e y Ω j Λ u
structure AbelianUniformizationData_1 (c : ProjectiveCoordinateCover A m) where
  (e : Q →+* ℂ) (ε : ℚ → Q) (M k : Equ_100) (X : Ab M e ε (Fin A.dim)) (y : TranslatedThresholdFamily A → Fin m → Q) (j : V (Fin A.dim) →+ BoundedCoefficientFamily (measure_estimate_of_continuous_graph A) e)
  (Λ : AddSubgroup (Fin A.dim → ℂ)) (u : AddSubgroup ((Fin A.dim → ℂ) × TranslatedThresholdFamily A)) (π : auxiliary_index_type (Fin A.dim) →+ TranslatedThresholdFamily A)
  (W : Matrix (Fin (8 * A.dim)) (Fin (8 * A.dim)) ℂ) (φ : Fin 8 → auxiliary_index_type (Fin (8 * A.dim)) →ₗ[ℚ] auxiliary_index_type (Fin A.dim)) (l : ℕ) (κ : ℂ)
  (θ : auxiliary_index_type (Fin (8 * A.dim)) → Q)
  exists_extension_matrix_data : NumberField M
  emb : TaggedMatrixPreservation c e y X.Ω j Λ u
  ana_103 : ∀ a, PairedCoreHypotheses.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl (π a) = j (chain_of_injective_reindexing a)
  un : PeriodIsogenyData X π W φ l
  finite_polynomial_system_estimate : w_arith.AbelianHeights_1.Dual.polynomial_linear_map_condition π.ker φ
  dyadic_quadratic_valuation_bound : PadicComplexRealization e W κ ε θ
  le : K ≤ k
  fd : FiniteDimensional ℚ k ∧ finrank ℚ k ≤ exists_ring_maps_with_nilpotent_images 1 A.dim * finrank ℚ K
  fix : ∀ (s : Q ≃ₐ[k] Q) (P : TranslatedThresholdFamily A), 8 • P = 0 → exists_independent_descent le s • P = P
  law : Ari_100 k ε θ fun s N U => ∀ a, N • a ∈ NondegenerateAdjointRepresentation _ → ∀ i, exists_independent_descent le s • π (φ i a) = π (φ i (U a))
def ideal_factorization_condition_1 : Prop := RelationTerm fun c => Nonempty (AbelianUniformizationData_1 c)
def universal_height_condition (P : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ} {c : ProjectiveCoordinateCover A m}, AbelianUniformizationData_1 c → Prop) : Prop :=
  RelationTerm fun c => ∀ s : AbelianUniformizationData_1 c, P s
variable {c : ProjectiveCoordinateCover A m}
def AbelianUniformizationData_1.Hom (s : AbelianUniformizationData_1 c) : Set (auxiliary_index_type (Fin A.dim) →ₗ[ℚ] auxiliary_index_type (Fin (8 * A.dim))) := {ψ | period_matrix_compatibility s.X.Ω s.W ψ ∧ ∀ a, s.π a = 0 → ψ a ∈ NondegenerateAdjointRepresentation _}
def prime_ideal_condition_9 : Prop := universal_height_condition fun {_ _ A _ _} s => ∃ ψ : Fin 8 → SeparatingLevelCoordinates A.dim (8 * A.dim), (∀ i, ψ i ∈ s.Hom ∧ RelativelyClosedPullbackField s.X.Ω s.W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (s.φ i b)) ∧
  (∀ a, ψ 4 a ∈ NondegenerateAdjointRepresentation _ → s.π a = 0) ∧ (∀ C y, RelativelyClosedPullbackField s.W s.W C y → RelativelyClosedPullbackField s.X.Ω s.W C (y ∘ₗ ψ 4)) ∧
  ∀ (f : period_endomorphism_algebra A) i, IsMonHom f → ∃ (a : SeparatingLevelCoordinates A.dim A.dim) (y : SeparatingLevelCoordinates (8 * A.dim) (8 * A.dim)), period_matrix_compatibility s.X.Ω s.X.Ω a ∧ (∀ b, push f (s.π b) = s.π (a b)) ∧ period_matrix_compatibility s.W s.W y ∧
    (∀ b ∈ NondegenerateAdjointRepresentation _, y b ∈ NondegenerateAdjointRepresentation _) ∧ y ∘ₗ ψ 4 = s.l • (ψ i ∘ₗ a)
def polynomial_descent_of_iterate : Prop := universal_height_condition fun s => ∀ ψ ∈ s.Hom, ∀ (γ : Q ≃ₐ[s.k] Q) a a', exists_independent_descent s.le γ • s.π a = s.π a' →
  HomogeneousEliminationData (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ (ψ a')) (γ ∘ exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ (ψ a))
def field_tower_property (P : ∀ {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {m : ℕ} {c : ProjectiveCoordinateCover A m} (_ : AbelianUniformizationData_1 c) {T : Type}
    [AddCommGroup T], (T → FiniteRelationWitnesses (Fin (8 * A.dim)) 4 → Q) → (auxiliary_index_type (Fin (8 * A.dim)) →+ T) → (T →+ bounded_field_relation (8 * A.dim)) → Prop) : Prop :=
  universal_height_condition fun s => ∀ (T : Type) [AddCommGroup T] x τ ρ, TorusCoordinateRealization (T := T) s.e s.W x τ ρ → P s x τ ρ
def compatible_level_coordinates (s : AbelianUniformizationData_1 c) {T : Type} [AddCommGroup T] (ρ : T →+ bounded_field_relation (8 * A.dim)) (ψ : SeparatingLevelCoordinates A.dim (8 * A.dim)) (f : TranslatedThresholdFamily A →+ T) : Prop :=
  ∀ N : Matrix _ _ ℂ, (∀ a, eve_101 s.W (chain_of_injective_reindexing (ψ a)) = N *ᵥ eve_101 s.X.Ω (chain_of_injective_reindexing a)) → ∀ z P (b : V (Fin (8 * A.dim))), (z, P) ∈ s.u → eve_101 s.W b = N *ᵥ z → ρ (f P) = b
def analytic_differentiability_condition_3 : Prop := field_tower_property fun {_ _ A _ _} s T _ x τ ρ => ∃ F : SeparatingLevelCoordinates A.dim (8 * A.dim) → TranslatedThresholdFamily A →+ T, (∀ ψ ∈ s.Hom, compatible_level_coordinates s ρ ψ (F ψ) ∧ EquivariantDomainMap s.y (x ∘ F ψ) ∧
    (∀ a, F ψ (s.π a) = τ (ψ a)) ∧ ((∀ a, ψ a ∈ NondegenerateAdjointRepresentation _ → s.π a = 0) → Function.Injective (F ψ)) ∧
    (∀ ψ' ∈ s.Hom, F (ψ - ψ') = F ψ - F ψ') ∧ ∀ (f : period_endomorphism_algebra A) (a : SeparatingLevelCoordinates A.dim A.dim), IsMonHom f → ψ ∘ₗ a ∈ s.Hom → (∀ b, push f (s.π b) = s.π (a b)) →
      ∀ P, F (ψ ∘ₗ a) P = F ψ (push f P))
def lattice_pair_integral_polynomial_condition : Prop := field_tower_property fun s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f (C : ℕ), compatible_level_coordinates s ρ ψ f → RelativelyClosedPullbackField s.X.Ω s.W C ψ →
  ∀ P, exists_ring_realization_of_stabilizer (ht ∘ x) (f P) ≤ (16 * C + 1) * exists_ring_realization_of_stabilizer (ht ∘ s.y) P
def linear_lift_of_pushforward : Prop := universal_height_condition fun {K _ A _ _} s => ∀ f : A.toOver ⟶ A.toOver, IsMonHom f → (∀ P P', push f (P + P') = push f P + push f P') ∧
  (∀ (γ : compatible_group_actions K) P, push f (γ • P) = γ • push f P) ∧ (∀ P : cartier_image_condition A, up A (ofMul (toMul P ≫ f)) = push f (up A P)) ∧
  ∃ N : Matrix _ _ ℂ, ∀ z P, (z, P) ∈ s.u → (N *ᵥ z, push f P) ∈ s.u
def product_locus_dimension_bound_1 : Prop := universal_height_condition fun {_ _ A _ _} s => ∀ S : Set (cartier_image_condition A), projective_polynomial_condition S → ∀ p n : ℕ, p.Prime → ¬ p ∣ n → ∀ P : TranslatedThresholdFamily A, n • P = 0 →
  P ∈ AddSubgroup.closure {P' | ∃ (f : period_endomorphism_algebra A) (b : TranslatedThresholdFamily A) (n' : ℕ), IsMonHom f ∧ b ∈ is_algebraic_of_mem_adjoin_1 s.y (AddSubgroup.closure (up A '' S)) ∧ ¬ p ∣ n' ∧ n' • b = 0 ∧
    P' = push f b}
def exists_uniform_bound_of_small_sq_integral (g d B : ℕ) : ℕ := (B + 2 * d) ^ ack 8 g
def exists_compatible_level_operators : Prop := field_tower_property fun {_ _ A _ _} s _ _ x τ _ => A.dim ≠ 0 →
  LevelEliminationConditions s.k (ack 5 A.dim) (NumberFieldEmbeddings_1.polynomial_level_bound (8 * A.dim) 4) x (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ) τ
def small_integral_dedekind_field_condition : Prop := universal_height_condition fun {_ _ A _ c} s => admissible_support_index c.height_1 ∧ ∀ P, c.iff_exists_bounded_block_data P = exists_ring_realization_of_stabilizer (ht ∘ s.y) (up A P)
def theta_valuation_condition : Prop := field_tower_property fun {_ _ A _ c} s _ _ x _ ρ => ∀ ψ ∈ s.Hom, ∀ f C, compatible_level_coordinates s ρ ψ f → RelativelyClosedPullbackField s.X.Ω s.W C ψ → ∀ P : cartier_image_condition A,
  LocalAutomorphismCompatibility s.k (x (f (up A P))) ∧ exists_ring_realization_of_stabilizer (ht ∘ x) (f (up A P)) ≤ (16 * C + 1) * c.iff_exists_bounded_block_data P
def intermediate_field_polynomial_condition_5 : Prop := universal_height_condition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ B (t : ℝ), Lw (ack 5 A.dim) (exists_ring_maps_with_nilpotent_images 1 A.dim * finrank ℚ K) B →
  projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → 1 ≤ exists_uniform_bound_of_small_sq_integral A.dim (finrank ℚ K) B * t ∧ GradedVanishingFiltration (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ) (exists_uniform_bound_of_small_sq_integral A.dim (finrank ℚ K) B * t)
def dedekind_field_condition_19 : Prop := ValuedPolynomialAlgebra.projective_point_field_condition → RelationTerm fun {K _ A _} c =>
  {P | (ack 11 (A.dim + finrank ℚ K) : ℕ) * c.iff_exists_bounded_block_data P ≤ 1}.encard ≤ (ack 11 (A.dim + finrank ℚ K) : ℕ)
def dedekind_field_hypothesis_7 : Prop := universal_height_condition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t H : ℝ, 0 ≤ t → projective_polynomial_condition {P | c.iff_exists_bounded_block_data P ≤ t} → GradedVanishingFiltration (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ) H →
  ∃ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.local_reduction_condition_2 w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ exists_uniform_bound_of_small_sq_integral A.dim (finrank ℚ K) 0 * (H + t + 1)
def dedekind_field_criterion : Prop := universal_height_condition fun {K _ A _ _} s => A.dim ≠ 0 → ∀ H, GradedVanishingFiltration (exists_homogeneous_polynomial_over_algebra 4 s.ε s.θ) H → ∀ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim,
  ω.Regular_1 → w_arith.AbelianHeights_1.Neron_1.affine_model_height_bound ω (H + (ack 31 A.dim : ℕ))
def filtered_model_lift_of_affine_height_bounds : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K) (H H' : ℝ), (H ≤ H' → rooted_direction_relation A H → rooted_direction_relation A H') ∧
  ∀ S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)), 1 ≤ H → (∀ w ∉ S, A.local_reduction_condition_2 w) → ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H → H' ≤ H →
    (∀ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1 → w_arith.AbelianHeights_1.Neron_1.affine_model_height_bound ω H') → rooted_direction_relation A H
def dedekind_field_estimate_4 : Prop := ∀ (K : Ground_1) (A : AbelianVariety_1 K) (S S' : Set (cartier_image_condition A)) (N : ℕ), N ≠ 0 →
  (∀ P ∈ S, N • P ∈ AddSubgroup.closure S') → projective_polynomial_condition S → projective_polynomial_condition S'
def finite_fiber_closure : Prop := ∀ g d, 4 * ack 11 (g + d) ^ 3 + ack 31 g * ack 11 (g + d) ≤ ack 32 (g + d) ∧
  exists_uniform_bound_of_small_sq_integral g d (ack 7 (ack 5 g + exists_ring_maps_with_nilpotent_images 1 g * d)) ≤ ack 11 (g + d)
def uniform_card_bound_of_log_height_le : Prop := dedekind_field_condition
def number_field_polynomial_condition_80 : Prop := ∀ (K : Ground_1) [NumberField K] (A : AbelianVariety_1 K), (∃ m, Nonempty (ProjectiveCoordinateCover A m)) ∧
  ∃ ω : AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim, ω.Regular_1

end CanonicalHeights_1
