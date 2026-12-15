import P.WittCoordinateLift_M04243

noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev power_series_order_ideal (g : ℕ) := Fin g ⊕ Fin g
abbrev Lie (g : ℕ) := LieSubalgebra ℚ (upper_half_plane_relation g ℚ)
abbrev FiniteRelationWitnesses (g M : ℕ) := power_series_order_ideal g → Fin M
abbrev HomogeneousDerivationPolynomial (g : ℕ) (R : Type) := Matrix (power_series_order_ideal g × power_series_order_ideal g) (power_series_order_ideal g × power_series_order_ideal g) R
variable {g : ℕ}

def ex (z : ℂ) : ℂ := exp (2 * Real.pi * I * z)
def exists_rational_intertwiner_of_weight_vanishing (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℚ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def number_field_evaluation_estimate (M : ℕ) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : ℂ := exists_rational_intertwiner_of_weight_vanishing τ fun i => ((c i : ℕ) : ℚ) / M
def bounded_period_functions (K : Set ℂ) (M : ℕ) : Set (WittCoordinateLift g → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧
    f = fun τ => eval (number_field_evaluation_estimate M τ) P}
def level_function_space (M : ℕ) : Set (WittCoordinateLift g → ℂ) := bounded_period_functions Set.univ M
def HomogeneousEliminationData {κ : Type} (x y : κ → ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ y = s • x
def trace_span_of_paired_scalars (g M : ℕ) : Subgroup (GermExpressionBound g) :=
  Subgroup.closure {γ | ∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ))}
def mem_of_iterate_smul_relation (Γ : Subgroup (GermExpressionBound g)) (X : Set (WittCoordinateLift g)) : Set (WittCoordinateLift g) := {τ | ∃ γ ∈ Γ, ∃ τ' ∈ X, τ = arithmeticAction_1 γ.1 τ'}
def ThresholdIndexedPath (P : ℕ → Prop) : Prop := ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
def tangent_minor_cross_identity (M : ℕ) (c₀ : FiniteRelationWitnesses g M) (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : ℂ := number_field_evaluation_estimate M τ c / number_field_evaluation_estimate M τ c₀
def complex_polynomial_ideal_degree_condition (F : Subfield ℂ) (M d : ℕ) (τ : WittCoordinateLift g) : Prop :=
  ∃ L : IntermediateField F ℂ, FiniteDimensional F L ∧ Module.finrank F L ≤ d ∧
    ∀ c₀ c, tangent_minor_cross_identity M c₀ τ c ∈ L
def upper_half_plane_action (α : upper_half_plane_relation g ℚ) (τ : WittCoordinateLift g) : WittCoordinateLift g :=
  ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₁₂) *
    ((α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (α.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂)⁻¹
def Med_100 (c : ℝ) (τ : WittCoordinateLift g) : Prop :=
  τ ∈ exi_130 g ∧ (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ (τ i i).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map im *ᵥ m) ∧ ∀ i j, |(τ i j).re| ≤ 1 / 2

def complex_of_rooted_direction_system (τ : WittCoordinateLift g) : upper_half_plane_relation g ℝ :=
  fromBlocks (τ.map re * (τ.map im)⁻¹) (-(τ.map im + τ.map re * (τ.map im)⁻¹ * τ.map re))
    (τ.map im)⁻¹ (-((τ.map im)⁻¹ * τ.map re))
def toR (A : upper_half_plane_relation g ℚ) : upper_half_plane_relation g ℝ := A.map (Rat.cast : ℚ → ℝ)
def exists_derivation_over_algebraic_extension (A : upper_half_plane_relation g ℤ) : upper_half_plane_relation g ℚ := A.map (Int.cast : ℤ → ℚ)
def PlaceSpecialization {R : Type} [CommRing R] (A : upper_half_plane_relation g R) : Prop := Aᵀ * J (Fin g) R + J (Fin g) R * A = 0
def upper_half_plane_condition_1 (𝔩 : Lie g) : Prop := ∀ A ∈ 𝔩, PlaceSpecialization A
abbrev derivation_residue_set (𝔩 : Lie g) : Submodule ℝ (upper_half_plane_relation g ℝ) := real_span_of_rational_matrices (𝔩 : Set (upper_half_plane_relation g ℚ))
def lie_subspace_compatible (𝔩 : Lie g) (τ : WittCoordinateLift g) : Prop :=
  τ ∈ exi_130 g ∧ upper_half_plane_condition_1 𝔩 ∧ ∀ A ∈ 𝔩, complex_of_rooted_direction_system τ * toR A - toR A * complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔩
def dist_le_of_approximates_linear (τ : WittCoordinateLift g) : Submodule ℝ (upper_half_plane_relation g ℝ) :=
  LinearMap.ker (LinearMap.mulLeft ℝ (complex_of_rooted_direction_system τ) + LinearMap.mulRight ℝ (complex_of_rooted_direction_system τ))
def analytic_sequence_of_auxiliary_hypotheses (𝔩 : Lie g) (τ₀ : WittCoordinateLift g) : Set (WittCoordinateLift g) := {τ ∈ exi_130 g | complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ₀ ∈ derivation_residue_set 𝔩}
def dyadic_quadratic_valuation_bound (𝔩 : Lie g) (τ : WittCoordinateLift g) : ℕ := Module.finrank ℝ ↥(derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ) / 2
def ultrafilter_bounded (𝔩 : Lie g) (τ : WittCoordinateLift g) : Prop := lie_subspace_compatible 𝔩 τ ∧ ∀ h_arg_6425 : Lie g, derivation_residue_set 𝔩 ⊓ dist_le_of_approximates_linear τ ≤ derivation_residue_set h_arg_6425 → 𝔩 ≤ h_arg_6425
def SmallRangeSequence (𝔥 : Lie g) (τ : WittCoordinateLift g) : Prop := τ ∈ exi_130 g ∧ upper_half_plane_condition_1 𝔥 ∧ complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥
def subobject_of_weighted_submodule (τ : WittCoordinateLift g) : Lie g := sInf {𝔥 | complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔥}
def sd (τ : WittCoordinateLift g) : ℕ := dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule τ) τ
def subalgebra_compatibility (U : Set (upper_half_plane_relation g ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : upper_half_plane_relation g ℤ, ∃ B : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension B) * Y).trace = 0
def complex_matrix_function_condition (τ : WittCoordinateLift g) : Prop := τ ∈ exi_130 g ∧ ∃ t : upper_half_plane_relation g ℚ, PlaceSpecialization t ∧
  ∀ A : upper_half_plane_relation g ℚ, PlaceSpecialization A → A * t = t * A → complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ

def congruent_at_prime (N : ℕ) (A B : upper_half_plane_relation g ℤ) : Prop := ∀ i j, (N : ℤ) ∣ (A - B) i j
structure GaloisLevelCompatibility (σ : ℂ ≃+* ℂ) (τ τ' : WittCoordinateLift g) (u : ℕ → upper_half_plane_relation g ℤ) : Prop where
  src : τ ∈ exi_130 g
  tgt : τ' ∈ exi_130 g
  cyclotomic_exponents_compatible : ∀ N N', 0 < N' → N ∣ N' → congruent_at_prime N (u N) (u N')
  mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
    congruent_at_prime N ((u N)ᵀ * J (Fin g) ℤ * u N) (k • J (Fin g) ℤ)
  val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : power_series_order_ideal g → ℤ,
    σ (exists_rational_intertwiner_of_weight_vanishing τ fun i => (y i : ℚ) / N) = κ * exists_rational_intertwiner_of_weight_vanishing τ' fun i => ((u N' *ᵥ y) i : ℚ) / N
def ScaledFiltrationCompatibility (u₁ finite_index_system_data : ℕ → upper_half_plane_relation g ℤ) (α β : upper_half_plane_relation g ℚ) : Prop :=
  ∃ (D : ℕ) (A B : upper_half_plane_relation g ℤ), 0 < D ∧ exists_derivation_over_algebraic_extension A = (D : ℚ) • α ∧ exists_derivation_over_algebraic_extension B = (D : ℚ) • β ∧
    ∀ N, 0 < N → congruent_at_prime N (finite_index_system_data N * A) (B * u₁ N)
def FinitePrefixPermutation (u : ℕ → upper_half_plane_relation g ℤ) (U U' : Set (upper_half_plane_relation g ℚ)) : Prop :=
  ∀ N, 0 < N → ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ U → ∃ B : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension B ∈ U' ∧ congruent_at_prime N (u N * A) (B * u N)

def DifferentiablePointGerm {κ : Type} (f : ℂ → κ → ℂ) : Prop := ∀ i, DifferentiableOn ℂ (fun t => f t i) (Metric.ball 0 1)
def complex_family_growth {κ : Type} (r : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (r + 1) → κ, ∃ P : MvPolynomial (Fin (r + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, eval (fun i => f t (j i)) P = 0
def exists_uniform_residue_bound {κ : Type} (A : ℂ → Matrix κ κ ℂ) (t : ℂ) (p : κ × κ) : ℂ := A t p.1 p.2
def PowerSeriesIntegralModel (τ : ℂ → WittCoordinateLift g) : Prop :=
  DifferentiablePointGerm (exists_uniform_residue_bound τ) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ exi_130 g) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, τ t ≠ τ 0
def cont_diff_at_complex_linear_apply {R : Type} [CommRing R] (v : HomogeneousDerivationPolynomial g R) (Y : upper_half_plane_relation g R) : upper_half_plane_relation g R :=
  Matrix.of fun i j => ∑ q : power_series_order_ideal g × power_series_order_ideal g, v (i, j) q * Y q.1 q.2
def derivation_to_triples (τ : WittCoordinateLift g) : Matrix (Fin g) (power_series_order_ideal g) ℂ := fromCols (1 : WittCoordinateLift g) (-τ)
def stacked_period_matrix (τ : WittCoordinateLift g) : Matrix (power_series_order_ideal g) (Fin g) ℂ := fromRows τ (1 : WittCoordinateLift g)
def weighted_witt_matrix_condition (v : HomogeneousDerivationPolynomial g ℂ) (τ : WittCoordinateLift g) : Prop := ∀ Y : upper_half_plane_relation g ℂ,
  (derivation_to_triples τ * Y * stacked_period_matrix τ = 0 → derivation_to_triples τ * cont_diff_at_complex_linear_apply v Y * stacked_period_matrix τ = 0) ∧
  (derivation_to_triples τ * Y = 0 ∧ Y * stacked_period_matrix τ = 0 → derivation_to_triples τ * cont_diff_at_complex_linear_apply v Y = 0 ∧ cont_diff_at_complex_linear_apply v Y * stacked_period_matrix τ = 0)

structure Base (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) : Prop where
  integral_of_derivation_valuation_bounds : ∀ i, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => number_field_evaluation_estimate M (Matrix.of τ) i)
    {τ | Matrix.of τ ∈ exi_130 g}
  card : ∀ T ∈ 𝒯, T.card = 4 ^ g
  mono : ∀ γ : GermExpressionBound g, ∃ (π : FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ), (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧
    (∀ T ∈ 𝒯, T.map π.toEmbedding ∈ 𝒯) ∧ ∀ τ ∈ exi_130 g, ∃ s : ℂ, s ^ (16 * M ^ 2) = (den γ.1 τ).det ^ (8 * M ^ 2) ∧
      ∀ i, number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) (π i) = s * ζ i * number_field_evaluation_estimate M τ i
  exists_bounded_eliminant_of_invariant_family : ∀ τ ∈ exi_130 g, ∃ T ∈ 𝒯, ∏ i ∈ T, number_field_evaluation_estimate M τ i ≠ 0
  decay : ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, Med_100 c τ → (∃ i, δ ≤ ‖number_field_evaluation_estimate M τ i‖) ∧ (∀ i, ‖number_field_evaluation_estimate M τ i‖ ≤ C) ∧
    ∀ T ∈ 𝒯, ‖∏ i ∈ T, number_field_evaluation_estimate M τ i‖ ≤ C * Real.exp (-(δ * ∑ i, (τ i i).im))
  image : ∀ x : FiniteRelationWitnesses g M → ℂ, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ exi_130 g, eval (number_field_evaluation_estimate M τ) P = 0) → eval x P = 0) → ∃ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) x
  sep : ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M τ') → ∃ γ ∈ trace_span_of_paired_scalars g M, τ' = arithmeticAction_1 γ.1 τ
  symplectic_phase_eq : ∀ γ ∈ trace_span_of_paired_scalars g M, congruent_at_prime (2 * M) γ.1 1 ∨ congruent_at_prime (2 * M) γ.1 (-1)
  scalar_eq_zero_of_tangent_relation : ∀ τ ∈ exi_130 g, ∀ (Δ : WittCoordinateLift g) (s : ℂ), Δ.IsSymm →
    (∀ i, deriv (fun t : ℂ => number_field_evaluation_estimate M (τ + t • Δ) i) 0 = s * number_field_evaluation_estimate M τ i) → Δ = 0
def absolute_value_hypothesis : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => 4 ∣ M ∧ ∃ 𝒯, Base g M c 𝒯
def valuation_reduction_principle : Prop := ∀ g, ∃ c : ℝ, 0 < c ∧ ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)
def zilber_pink_height_bound_1 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (h : MvPolynomial κ ℂ)
  (n : ℕ) (A : Set (κ → ℂ)), P.IsPrime → vanishingIdeal ℂ A = P →
  (∀ q : Fin (n + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ aeval q R ∈ P) →
  (∀ x ∈ closure A, eval x h ≠ 0 → x ∈ A) →
  (∀ x ∈ A, eval x h ≠ 0 → ∃ (Φ : (Fin n → ℂ) → κ → ℂ) (r : ℝ), 0 < r ∧ Φ 0 = x ∧
    DifferentiableOn ℂ Φ (Metric.ball 0 r) ∧ Function.Injective (fderiv ℂ Φ 0) ∧
    ∀ w ∈ Metric.ball (0 : Fin n → ℂ) r, Φ w ∈ A) →
  ∀ x ∈ zeroLocus ℂ P, eval x h ≠ 0 → x ∈ A

def holds_for_admissible_forms : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (τ : ℂ → WittCoordinateLift g) (c₀ : FiniteRelationWitnesses g M), PowerSeriesIntegralModel τ →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, number_field_evaluation_estimate M (τ t) c₀ ≠ 0) → ∃ 𝔩 : Lie g, lie_subspace_compatible 𝔩 (τ 0) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 (τ 0)) ∧
    ∀ a b, complex_family_growth a (exists_uniform_residue_bound τ) → complex_family_growth b (fun t => tangent_minor_cross_identity M c₀ (τ t)) → dyadic_quadratic_valuation_bound 𝔩 (τ 0) + 1 ≤ a + b
def local_approximation_bound : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ W : Set (WittCoordinateLift g), matrix_domain_condition (level_function_space M) W →
  ∃ (B : Set (WittCoordinateLift g)) (h : WittCoordinateLift g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ level_function_space M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) B) ∧
    (∀ M', ∀ f ∈ level_function_space M', ∀ f' ∈ level_function_space M', (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) ∧
    (∀ τ ∈ B, ultrafilter_bounded 𝔩 τ ∧ B ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → GermExpressionBound g),
      (∀ i, γ i ∈ trace_span_of_paired_scalars g M ∧ ∀ τ ∈ B, arithmeticAction_1 (γ i).1 τ ∈ B) ∧ ∀ Y : upper_half_plane_relation g ℚ, PlaceSpecialization Y →
        A * Y - Y * A = ∑ i, c i • (exists_derivation_over_algebraic_extension (γ i).1 * Y * exists_derivation_over_algebraic_extension (γ i)⁻¹.1 - Y)
def differential_field_condition_15 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (V : Set (WittCoordinateLift g)) (c ε : ℝ), Closed_1 (level_function_space M) V → 0 < c → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (WittCoordinateLift g)) (v : WittCoordinateLift g → HomogeneousDerivationPolynomial g ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ Med_100 c p ∧ weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
      PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ weighted_witt_matrix_condition (w t) (τ t)
def witt_height_condition (F : Subfield ℂ) (M : ℕ) (V : Set (WittCoordinateLift g)) : Prop := ∃ c κ : ℕ, ∀ d : ℕ, ∀ τ ∈ V, complex_polynomial_ideal_degree_condition F M d τ →
  ∃ (𝔥 : Lie g) (N : ℕ), SmallRangeSequence 𝔥 τ ∧ dyadic_quadratic_valuation_bound 𝔥 τ = sd τ ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N ∧ N ≤ c * d ^ κ
def theta_relations_field_condition : Prop := ∀ g, ThresholdIndexedPath fun M => witt_height_condition ⊥ M (exi_130 g)

def unlikely_intersection_height_bound_2 : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (σ : ℂ ≃+* ℂ), ∀ τ ∈ exi_130 g, ∃ τ' u, GaloisLevelCompatibility σ τ τ' u ∧
  ∃ k : ℤ, u (2 * M ^ 2) = fromBlocks (k • 1) 0 0 1 ∧ σ (ex (1 / (2 * M ^ 2))) = ex (k / (2 * M ^ 2))
def zilber_pink_height_condition_3 : Prop := ∀ g σ (τ τ' τ'' : WittCoordinateLift g) u u'' (α : upper_half_plane_relation g ℚ), α ∈ symplecticGroup (Fin g) ℚ →
  GaloisLevelCompatibility σ τ τ' u → GaloisLevelCompatibility σ (upper_half_plane_action α τ) τ'' u'' →
    ∃ β ∈ symplecticGroup (Fin g) ℚ, ScaledFiltrationCompatibility u u'' α β ∧ τ'' = upper_half_plane_action β τ'
def elimination_zilber_pink_height_bound : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u →
  (∃ u', GaloisLevelCompatibility σ.symm τ' τ u' ∧ ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1) ∧
  ∀ φ : upper_half_plane_relation g ℚ, complex_of_rooted_direction_system τ * toR φ = toR φ * complex_of_rooted_direction_system τ → ∃ φ', ScaledFiltrationCompatibility u u φ φ' ∧ complex_of_rooted_direction_system τ' * toR φ' = toR φ' * complex_of_rooted_direction_system τ'
def height_condition : Prop := ∀ g, (∀ σ σ' (τ τ' τ'' : WittCoordinateLift g) u u', GaloisLevelCompatibility σ τ τ' u → GaloisLevelCompatibility σ' τ' τ'' u' →
    GaloisLevelCompatibility (σ.trans σ') τ τ'' fun N => u' N * u N) ∧
  ∀ γ : GermExpressionBound g, ∀ τ ∈ exi_130 g, congruent_at_prime 4 γ.1 1 ∨ congruent_at_prime 4 γ.1 (-1) → GaloisLevelCompatibility (RingEquiv.refl ℂ) τ (arithmeticAction_1 γ.1 τ) fun _ => γ.1
def alg_of_size_of_invariant_siegel_quot : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ (𝔩 : Lie g) τ, lie_subspace_compatible 𝔩 τ →
  matrix_domain_condition (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) ∧ dim (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ)) = dyadic_quadratic_valuation_bound 𝔩 τ
def unlikely_intersection_height_bound_3 : Prop := ∀ g σ (τ τ' : WittCoordinateLift g) u, GaloisLevelCompatibility σ τ τ' u → sd τ' = sd τ ∧
  ∀ 𝔩 : Lie g, ultrafilter_bounded 𝔩 τ → ∃ h_arg_6425 : Lie g, ultrafilter_bounded h_arg_6425 τ' ∧ FinitePrefixPermutation u 𝔩 h_arg_6425 ∧
    Module.finrank ℚ h_arg_6425 = Module.finrank ℚ 𝔩 ∧ dyadic_quadratic_valuation_bound h_arg_6425 τ' = dyadic_quadratic_valuation_bound 𝔩 τ ∧ (𝔩 ≤ subobject_of_weighted_submodule τ → h_arg_6425 ≤ subobject_of_weighted_submodule τ') ∧
    ∀ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ, ∃ τ₁' ∈ analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ', ∃ u₁, GaloisLevelCompatibility σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : GermExpressionBound g,
      congruent_at_prime 4 γ.1 1 ∧ arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 τ' ∧ congruent_at_prime N (u₁ N) (γ.1 * u N)
def unlikely_intersection_height_bound : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔩 : Lie g) τ N, Med_100 c τ → lie_subspace_compatible 𝔩 τ →
  subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N → ∃ v : HomogeneousDerivationPolynomial g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
    ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0
def polynomial_list_criterion : Prop := ∀ g, ThresholdIndexedPath fun M => search_procedure_spec (level_function_space M) (trace_span_of_paired_scalars g M) ∧ witt_lift_matrix_differential_condition (level_function_space M) (trace_span_of_paired_scalars g M)

end SiegelGeometry
