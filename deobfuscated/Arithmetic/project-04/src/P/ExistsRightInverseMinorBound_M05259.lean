import P.ExistsEmbeddingTranscendentalImage_M65803
import P.Algebraic_M91589
import P.TranslatedFrame_M48040

noncomputable section

open Set Module w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k K n) in
abbrev Int_103 : Type := PolynomialReconstructionConditions k (![0, 1] : Fin (0 + 2) → K) n

def weighted_sum_condition.indexed_sum_condition (P : weighted_sum_condition K) (S : Set K) (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len) : Prop :=
  (∀ i, P.w i (l i) ≠ 0 ∧ ∀ j, P.w i j / P.w i (l i) ∈ S) ∧ (P.w 4 (l 4) ∈ S ∨ (P.w 4 (l 4))⁻¹ ∈ S) ∧
    P.w 3 (l 3) / P.w 2 (l 2) / ∏ i, z i ^ a i ∈ S ∧ (∏ i, z i ^ a i) / (P.w 3 (l 3) / P.w 2 (l 2)) ∈ S

def kernel_continuity_condition (A : Int_103 k K n) (c : ℕ) (ω : Fin A.N → K) : Prop :=
  ∀ b, ω b ≠ 0 ∧ ∀ b', (A.σ b / A.σ b') ^ c * (ω b / ω b') ∈ A.ring b'

def integral_polynomial_coefficient (A : Int_103 k K n) (a : Fin A.N → Fin n → ℕ) (b : Fin A.N) : K := A.compact_chart_density_gluing b / exists_mul_representative (a b) (A.z b)

def exists_projective_differential_spanning_data : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : weighted_sum_condition K),
  Nonempty (ProjectiveImageCriterion k K) → HasTrdeg_1 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates_1 k (P.w 2) (P.w 3 l)) →
  ∃ Y : ProjectiveImageCriterion k K, ∀ b, Algebra.FormallySmooth k (Y.exists_chart_for_parameter_fiber b) ∧ ∀ q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b), q.asIdeal.IsMaximal →
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin 5 → Fin P.len), DifferentialSpanningFamily k ![0, 1] (localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q) z 0 ∧
      P.indexed_sum_condition (localization_at_prime_1 (Y.exists_chart_for_parameter_fiber b) q) z a l

def exists_integral_indexed_sum_data : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : weighted_sum_condition K),
  Nonempty (ProjectiveImageCriterion k K) → HasTrdeg_1 k K n → (∀ i, ∃ l, P.w i l ≠ 0) → (∀ l, Dominates_1 k (P.w 2) (P.w 3 l)) →
    ∃ (A : Int_103 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
      ∀ b, P.indexed_sum_condition (A.ring b) (A.z b) (a b) (l b)

def local_differential_bound : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (n : ℕ) (P : weighted_sum_condition K)
  (A : Int_103 k K n) (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len),
  (∀ b, P.indexed_sum_condition (A.ring b) (A.z b) (a b) (l b)) → ∃ c, A.extension_values_compatible c ∧
    kernel_continuity_condition A c (integral_polynomial_coefficient A a) ∧ kernel_continuity_condition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)

def valued_differential_condition : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (n : ℕ) (z : Fin n → K) (a : Fin n → ℕ)
  (D : Fin n → Derivation k K K) (O : ValuationSubring K), (∀ i, z i ∈ O ∧ z i ≠ 0) → ∃ u : Fin n → K,
    (1 ≤ O.valuation (∏ i, z i ^ a i) → ∀ i, O.valuation (u i) = 1) ∧
      O.valuation (derivation_height D u) = O.valuation (exists_section_derivative_matrix D z / exists_mul_representative a z)

def uniform_cusp_block_normal_form : Prop := uniform_flag_lifting_condition fun {n _ _ _} _ U _ _ T c => ∀ Λ, U.IsMeromorphicUnitAtCusp Λ → (∀ γ, (T γ).ideal_character_condition Λ) →
  U.BlockNormalForm Λ (c * (n + 2))

def valued_differential_condition_1 : Prop := ∀ (n N : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (T : Fin N → PowerSeriesFrobeniusLift X n)
  (θ κ : X → ℝ) (a : Fin N → Fin n → ℕ), U.radial_contraction_and_connected → field_coordinate_relations U T → ContinuousOn θ U.Ω → ContinuousOn κ U.Ω →
  (∀ γ, ((T γ).isomorphic_blowup_sequences θ fun ζ => (∏ i, ζ i ^ a γ i)⁻¹) ∧ (T γ).isomorphic_blowup_sequences κ fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a γ) ζ) →
    ∀ ε > (0 : ℝ), U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤

def effective_form_and_flag_transfer : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ φ' : X → ℝ),
  (∀ (T : PowerSeriesFrobeniusLift X n) (l l' : Space_1 n → ℂ) (e : ℤ), T.isomorphic_blowup_sequences φ l → T.isomorphic_blowup_sequences φ' l' →
    T.isomorphic_blowup_sequences (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e) ∧
  (∀ (T : PowerSeriesFrobeniusLift X n) (e : ℤ), T.ideal_character_condition 0 ∧ (T.ideal_character_condition φ → T.ideal_character_condition φ' → T.ideal_character_condition (φ + (e : ℝ) • φ'))) ∧
  (∀ (N : ℕ) (T : Fin N → PowerSeriesFrobeniusLift X n), U.radial_contraction_and_connected → field_coordinate_relations U T → ContinuousOn φ U.Ω → ContinuousOn φ' U.Ω →
    (∀ γ, ∃ l, (T γ).isomorphic_blowup_sequences φ l ∧ (T γ).isomorphic_blowup_sequences φ' l) → U.Le φ φ') ∧
  (U.Le φ φ' → U.derivation_coordinate_valuation φ ⊆ U.derivation_coordinate_valuation φ' ∧ (U.EffectiveForm_1 φ → U.EffectiveForm_1 φ') ∧
    (U.Le φ' φ → ∀ A : Tow_100 X, A.boundary_flag_condition U φ → A.boundary_flag_condition U φ'))

def effective_form_linear_combination_with_buffer : Prop := ∀ (n e a b : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ φ' B : X → ℝ), U.radial_contraction_and_connected →
  (∀ ε > (0 : ℝ), U.EffectiveForm_1 (φ + ε • U.α)) → (∀ ε > (0 : ℝ), U.EffectiveForm_1 (φ' + ε • U.α)) → U.Le 0 B →
    U.EffectiveForm_1 ((e : ℝ) • B - U.α) → U.EffectiveForm_1 ((a : ℝ) • φ + (b : ℝ) • φ' + B)

def valuation_differential_bound_1 : Prop := ∀ (n r : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (y : Fin r → X → ℂ)
  (b : Fin n → Fin r) (Λ : X → ℝ), U.radial_contraction_and_connected → (∀ i, U.is_differentiable_function (y i)) → U.Indep (y ∘ b) 1 → ContinuousOn Λ U.Ω →
    U.EffectiveForm_1 Λ → ∃ g ∈ U.exists_spanning_families_of_power_bound (Λ + (n + 1 : ℝ) • fun x => Real.log (1 + sq_le_sum_norm_pow_sq y x)), g ≠ 0

def flag_growth_coordinate_inclusion : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (A : Tow_100 X) (κ Λ : X → ℝ),
  U.radial_contraction_condition → A.boundary_flag_growth_condition U κ Λ → U.exists_spanning_families_of_power_bound Λ ⊆ U.derivation_coordinate_valuation (κ + Λ)

variable [Algebra k ℂ]

def transcendental_reciprocal_coprime (A : Int_103 k K n) {R : Subalgebra k K} (U : BoundaryClosedFlags (TorusCoordinateRealization R) n) (c : ℕ) (ω : Fin A.N → K) (φ : TorusCoordinateRealization R) : ℝ :=
  Real.log (exists_bounded_radical_certificate (φ.exi_110 fun b => A.σ b ^ c * ω b)) - c * U.α φ

def weighted_sum_condition.exi_138 (P : weighted_sum_condition K) {R : Subalgebra k K} (φ : TorusCoordinateRealization R) : ℝ := Real.log (1 + exists_bounded_radical_certificate (φ.exi_110 (P.w 4)))

def differential_valuation_compatibility : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (A : Int_103 k K n)
  (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n), A.extension_values_compatible c → A.AuxiliarySizeBounds R → ClopenCoordinateChart U A.coordinate_derivation A.D →
  (∀ ω, kernel_continuity_condition A c ω → (∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) → U.SeparatedBasisData (transcendental_reciprocal_coprime A U c ω + (c : ℝ) • U.α) ∧
    ∀ b T, A.local_series_growth b T → T.FiniteLeftContinuousFiltration U → T.isomorphic_blowup_sequences (transcendental_reciprocal_coprime A U c ω) (TorusCoordinateRealization.val (ω b) ∘ T.ι)) ∧
  ∀ b T, A.local_series_growth b T → T.FiniteLeftContinuousFiltration U → (∀ s ∈ R, DifferentiableOn ℂ (TorusCoordinateRealization.val s ∘ T.ι) T.prime_quotient_substitution_relations) ∧
    ∀ (r : ℕ) (w : Fin r → K) (s : K), s ≠ 0 → s ∈ R → s⁻¹ ∈ R → (∀ j, w j / s ∈ A.ring b) → (∃ j, s / w j ∈ A.ring b ∧
      w j ≠ 0) → T.isomorphic_blowup_sequences (fun φ => Real.log (exists_bounded_radical_certificate (φ.exi_110 w))) (TorusCoordinateRealization.val s ∘ T.ι)

def torus_flag_bound (Q : ∀ {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ} {R : Subalgebra k K}
    (A : Int_103 k K n), weighted_sum_condition K → (Fin A.N → Fin n → ℕ) → BoundaryClosedFlags (TorusCoordinateRealization R) n → ℕ → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n c : ℕ) (P : weighted_sum_condition K) (A : Int_103 k K n)
    (a : Fin A.N → Fin n → ℕ) (l : Fin A.N → Fin 5 → Fin P.len) (R : Subalgebra k K) (U : BoundaryClosedFlags (TorusCoordinateRealization R) n), (∀ b, P.indexed_sum_condition (A.ring b) (A.z b) (a b) (l b)) →
    A.extension_values_compatible c → kernel_continuity_condition A c (integral_polynomial_coefficient A a) → (kernel_continuity_condition A c fun b => P.w 0 (l b 0) / P.w 1 (l b 1)) → A.AuxiliarySizeBounds R →
    (∀ i j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R) → ClopenCoordinateChart U A.coordinate_derivation A.D → 0 < P.m → Q A P a U c

def local_derivation_condition_2 : Prop := torus_flag_bound fun A P a U c => (∀ i, U.SeparatedBasisData (P.exists_embedding_transcendental_image i)) ∧ U.SeparatedBasisData P.exi_138 ∧
  ∃ (N : ℕ) (b : Fin N → Fin A.N) (T : Fin N → PowerSeriesFrobeniusLift _ _) (infinite_place_bounds_1 ψ : _ → ℝ) (σ : _) (a₀ : _),
    U.boundary_flag_compatible (TorusCoordinateRealization.exi_110 ![0, 1]) ∧ SmoothValuationAtlas U (TorusCoordinateRealization.exi_110 ![0, 1]) infinite_place_bounds_1 T σ a₀ c ∧ U.Le ψ P.ψ ∧ U.Le P.ψ ψ ∧ U.Le 0 P.θ ∧
    U.SeparatedBasisData ((P.m : ℝ) • ψ + (c : ℝ) • U.α) ∧ U.SeparatedBasisData (transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a) + (c : ℝ) • U.α) ∧ ∀ γ,
      ((T γ).isomorphic_blowup_sequences P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹) ∧
      ((T γ).isomorphic_blowup_sequences (transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a)) fun ζ => (T γ).J ((T γ).ι ζ) / exists_mul_representative (a (b γ)) ζ) ∧
      (T γ).ideal_character_condition U.α ∧ (T γ).ideal_character_condition ((P.m : ℝ) • ψ) ∧ (T γ).ideal_character_condition (transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a)) ∧
      (T γ).ideal_character_condition P.exi_138 ∧ ∀ i, (T γ).ideal_character_condition (P.exists_embedding_transcendental_image i)

def target (A : Int_103 k K n) (P : weighted_sum_condition K) (a : Fin A.N → Fin n → ℕ) {R : Subalgebra k K} (U : BoundaryClosedFlags (TorusCoordinateRealization R) n)
    (c M j e r : ℕ) : TorusCoordinateRealization R → ℝ :=
  (M : ℝ) • transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a) - (j : ℝ) • (P.exists_embedding_transcendental_image 0 - P.exists_embedding_transcendental_image 1) - (e : ℝ) • P.exists_embedding_transcendental_image 4 + (r : ℝ) • P.exi_138

def tower_bounds_for_polynomial_degree_and_size : Prop := torus_flag_bound fun {_ _} _ _ _ _ {n _} A P a U c => ∀ B : Tow_100 _, 0 < n → B.boundary_flag_condition U P.ψ →
  B.bounded_polynomial_representation_1 U P.θ → U.rational_exponent_condition P.θ → (∀ ε > (0 : ℝ), U.EffectiveForm_1 (transcendental_reciprocal_coprime A U c (integral_polynomial_coefficient A a) - P.ψ + ε • U.α)) ∧ ∀ M j e r,
    ContinuousOn (target A P a U c M j e r) U.Ω ∧
      U.exists_spanning_families_of_power_bound (target A P a U c M j e r) ⊆ U.derivation_coordinate_valuation (target A P a U c (M + 1) j e r)

def torus_flag_valuation_bound : Prop := torus_flag_bound fun {_ K} _ _ _ _ {_ _} A P a U c => ∀ M j e r,
  (∃ h ∈ U.derivation_coordinate_valuation (target A P a U c M j e r), h ≠ 0) → ∃ f ≠ (0 : K), ∀ (O : ValuationSubring K) b,
    (∀ x ∈ A.ring b, x ∈ O) → ∀ B, 1 ≤ B → (∀ p, O.valuation (P.w 4 p) ≤ B) → ∀ l p, ∃ l',
      O.valuation (P.w 0 l ^ j * P.w 4 p ^ e * f) ≤ O.valuation (P.w 1 l') ^ j * B ^ r * O.valuation (integral_polynomial_coefficient A a b) ^ M

structure ValuationGrowthHypotheses : Prop where
  exists_bihomogeneous_coordinates : EquivariantRadialContraction
  point : weighted_sq_integral_interpolation
  scheme_criterion_1 : Hyperbolic_1.Log_1.valuation_subalgebra_condition
  homogeneous_ideal_dependence : Hyperbolic_1.dominating_transcendence_basis
  aev_100 : prime_absolute_value_condition_4
  away : differential_spanning_localization_law
  eventually_transfer_to_alg_closed_fields : valuation_extension_condition_19
  intermediate_field_ideal_condition_6 : valuation_lifting_condition_6
  two : valuation_comparison_condition_21
  glue : PoleBoundData
  exi_138 : ContainsSpecialLinear_1
  dense_rational_place_criterion : exists_clopen_chart_over_subalgebra
  projection : AuxiliaryPolynomialData
  valuation_cover_family : valuation_extension_condition_14
  finite_coordinate_condition_14 : smooth_atlas_of_local_series_growth
  common : quotient_differential_continuity_condition
  analytic_family_specialization_1 : weighted_norm_sq_le_jacobian_bound
  cover : paired_integral_lt_top_of_chart_bounds
  integral : continuous_differentiability_condition
  limit : germ_witness_extends_to_closure
  level : proper_flat_model_field_range_extension
  bound : meromorphic_extension_property
  meromorphic_continuity : meromorphic_continuation_condition_1
  derivation_estimate_of_squarefree : FiltrationBreakpoints.analytic_derivative_condition_20
  evaluation_at_injective_places : FiltrationBreakpoints.analytic_differentiation_property
  positive : measure_condition_5

def projective_spanning_of_valuation_growth : Prop := ValuationGrowthHypotheses → exists_projective_differential_spanning_data
def differential_atlas_condition : Prop := ValuationGrowthHypotheses → exists_projective_differential_spanning_data → exists_integral_indexed_sum_data
def cocycle_condition : Prop := ValuationGrowthHypotheses → local_differential_bound
def principal_parts_condition : Prop := ValuationGrowthHypotheses → effective_form_and_flag_transfer
def principal_parts_exactness : Prop := ValuationGrowthHypotheses → effective_form_and_flag_transfer → uniform_cusp_block_normal_form
def valued_differential_of_valuation_growth : Prop := ValuationGrowthHypotheses → valued_differential_condition_1
def summation_condition : Prop := ValuationGrowthHypotheses → effective_form_linear_combination_with_buffer
def adjoint_condition : Prop := ValuationGrowthHypotheses → valuation_differential_bound_1
def flag_inclusion_of_valuation_growth : Prop := ValuationGrowthHypotheses → flag_growth_coordinate_inclusion
def weight_condition : Prop := ValuationGrowthHypotheses → differential_valuation_compatibility
def weighted_principal_parts_condition : Prop := ValuationGrowthHypotheses → effective_form_and_flag_transfer → differential_valuation_compatibility → local_derivation_condition_2
def local_exactness_comparison : Prop := ValuationGrowthHypotheses → effective_form_and_flag_transfer → uniform_cusp_block_normal_form → valued_differential_condition_1 → flag_growth_coordinate_inclusion → local_derivation_condition_2 → tower_bounds_for_polynomial_degree_and_size
def differential_form_condition : Prop := ValuationGrowthHypotheses → local_derivation_condition_2 → torus_flag_valuation_bound
def differential_gluing_criterion : Prop := ValuationGrowthHypotheses → exists_integral_indexed_sum_data → local_differential_bound → valued_differential_condition → effective_form_linear_combination_with_buffer → valuation_differential_bound_1 → tower_bounds_for_polynomial_degree_and_size →
  torus_flag_valuation_bound → system_solution_condition
def valuation_cover_condition : Prop := system_solution_condition → system_extension_property

theorem differential_bound_of_valuation_cover (loc : projective_spanning_of_valuation_growth) (atlas : differential_atlas_condition) (cocycles : cocycle_condition) (frame : valued_differential_condition)
    (principal : principal_parts_condition) (exact : principal_parts_exactness) (finite : valued_differential_of_valuation_growth) (sum : summation_condition)
    (adjoint : adjoint_condition) (base : flag_inclusion_of_valuation_growth) (weights : weight_condition) (valuation_cover_family : weighted_principal_parts_condition)
    (absolute_value_extension_estimate : local_exactness_comparison) (form : differential_form_condition) (filtered_piece_le_homogeneous_image : differential_gluing_criterion) (h : ValuationGrowthHypotheses) : system_solution_condition :=
  have hd := valuation_cover_family h (principal h) (weights h)
  filtered_piece_le_homogeneous_image h (atlas h (loc h)) (cocycles h) frame (sum h) (adjoint h)
    (absolute_value_extension_estimate h (principal h) (exact h (principal h)) (finite h) (base h) hd) (form h hd)

end w_arith.PolynomialLinearAlgebra_1.Cone
