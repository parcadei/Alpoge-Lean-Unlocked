import P.DifferentialHeightData_M94773

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def witt_function_condition (u : WittCoordinateLift g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => u (Matrix.of τ)) {τ | Matrix.of τ ∈ exi_130 g}
structure InvariantPeriodFunction (M b : ℕ) (u : WittCoordinateLift g → ℂ) : Prop where
  integral_of_derivation_valuation_bounds : witt_function_condition u
  inv : ∀ τ ∈ exi_130 g, ∀ τ' ∈ exi_130 g, ∀ s : ℂ, number_field_evaluation_estimate M τ' = s • number_field_evaluation_estimate M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ exi_130 g, ‖u τ‖ ≤ C * ‖number_field_evaluation_estimate M τ‖ ^ b
def exists_bounded_eliminant_of_invariant_family (M : ℕ) (T : Finset (FiniteRelationWitnesses g M)) (τ : WittCoordinateLift g) : ℂ := ∏ i ∈ T, number_field_evaluation_estimate M τ i
def InvariantOrthogonalityConditions (g : ℕ) (c c' η : ℝ) : Prop := ∀ (U : Submodule ℝ (upper_half_plane_relation g ℝ)) (J₀ : upper_half_plane_relation g ℝ), ∃ R : ℝ,
  ∀ τ : WittCoordinateLift g, Med_100 c τ → complex_of_rooted_direction_system τ - J₀ ∈ U → R ≤ witt_lift_scale τ → ∃ S : Matrix (Fin g) (Fin g) ℝ,
    aeval_zero_of_universal_vanishing S ∈ U ∧ η * witt_lift_scale τ ≤ S.trace ∧ ∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ,
      B.IsSymm ∧ Med_100 c' (τ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))
def Sig_100 (g M : ℕ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) : Prop := 0 < M ∧ 4 ∣ M ∧ ∃ c c' η : ℝ,
  0 < c' ∧ c' ≤ c ∧ 0 < η ∧ (∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)) ∧ InvariantOrthogonalityConditions g c c' η ∧ Base g M c' 𝒯
def smoothness_condition : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ 𝒯, Sig_100 g M 𝒯
structure AnalyticLocalSection (X : Set (WittCoordinateLift g)) (τ₀ : WittCoordinateLift g) (m : ℕ) (D : Set (Fin m → ℂ)) (Φ : (Fin m → ℂ) → WittCoordinateLift g) : Prop where
  op : IsOpen D
  conv : Convex ℝ D
  zero : (0 : Fin m → ℂ) ∈ D
  val : Φ 0 = τ₀
  integral_of_derivation_valuation_bounds : DifferentiableOn ℂ (fun w i j => Φ w i j) D
  prime_degree_bounds_map_cast_int_matrix : Φ '' D = X
  inv : ∃ Ψ : WittCoordinateLift g → Fin m → ℂ, ContinuousOn Ψ (exi_130 g) ∧ ∀ w ∈ D, Ψ (Φ w) = w
  scalar_eq_zero_of_tangent_relation : Function.Injective (fderiv ℂ (fun w i j => Φ w i j) 0)
def con_100 {κ : Type} (b : κ → ℕ) (u : κ → WittCoordinateLift g → ℂ) (X : Set (WittCoordinateLift g)) : Set (κ → ℂ) :=
  {x | ∃ s : ℂ, s ≠ 0 ∧ ∃ τ ∈ X, ∀ i, x i = s ^ b i * u i τ}

def continuous_action_condition : Prop := ∀ (n : ℕ) (κ : Type) [Fintype κ] (f : (Fin n → ℂ) → κ → ℂ) (D : Set (Fin n → ℂ)),
  IsOpen D → DifferentiableOn ℂ f D → ContDiffOn ℂ 1 f D
def height_bound_of_continuous_action : Prop := continuous_action_condition → zilber_pink_height_bound_1
def uniform_lie_comparison : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' η : ℝ, 0 < c' ∧ c' ≤ c ∧ 0 < η ∧ InvariantOrthogonalityConditions g c c' η
def exists_algebraically_independent_components : Prop := absolute_value_hypothesis → valuation_reduction_principle → uniform_lie_comparison → smoothness_condition
def binary_lie_comparison_property : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 →
  (∀ γ : GermExpressionBound g, γ ∈ trace_span_of_paired_scalars g M ↔ ∀ τ ∈ exi_130 g, HomogeneousEliminationData (number_field_evaluation_estimate M τ) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ))) ∧
  (trace_span_of_paired_scalars g M).Normal ∧ (trace_span_of_paired_scalars g M).FiniteIndex ∧ (∀ τ ∈ exi_130 g, number_field_evaluation_estimate M τ ≠ 0) ∧
  (∀ (γ : GermExpressionBound g) W, Closed_1 (level_function_space M) W → Closed_1 (level_function_space M) (arithmeticAction_1 γ.1 '' W)) ∧
  (∀ W, Closed_1 (level_function_space M) W → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) W = W) ∧
  (∀ (γ : GermExpressionBound g), ∀ τ ∈ exi_130 g, ‖number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖number_field_evaluation_estimate M τ‖ ^ 2) ∧
  ∀ k (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k → InvariantPeriodFunction M k fun τ => eval (number_field_evaluation_estimate M τ) P
def root_pairing_trichotomy_2 : Prop := ∀ g (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∃ D Φ, AnalyticLocalSection (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) τ₀ (dyadic_quadratic_valuation_bound 𝔩 τ₀) D Φ
def derivative_independence : Prop := ∀ (m : ℕ) (D : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ), IsOpen D → Convex ℝ D →
  DifferentiableOn ℂ f D → (∀ w ∈ D, (∀ᶠ w' in nhds w, f w' = 0) → ∀ w' ∈ D, f w' = 0) ∧
  ∀ f', DifferentiableOn ℂ f' D → (∀ w ∈ D, f w * f' w = 0) → (∀ w ∈ D, f w = 0) ∨ ∀ w ∈ D, f' w = 0
def differential_independence_3 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∀ T ∈ 𝒯, ∃ K ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, IsCompact K ∧
  ∀ (k : ℕ) (u : WittCoordinateLift g → ℂ) (s : ℝ), InvariantPeriodFunction M k u → 0 ≤ s →
    (∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ s * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k)) →
    ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, τ ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) K ∨
      ‖exists_bounded_eliminant_of_invariant_family M T τ ^ (k + 1) * u τ‖ ≤ s / 2 * ‖number_field_evaluation_estimate M τ‖ ^ (4 ^ g * (k + 1) + k)
def norm_le_of_disk_sample_bounds : Prop := ∀ (f : ℂ → ℂ) (L : ℕ) (ρ s ε : ℝ), 0 < L → 0 < ρ → ρ ≤ 1 / 2 →
  DifferentiableOn ℂ f (Metric.ball 0 2) → (∀ z ∈ Metric.ball (0 : ℂ) 2, ‖f z‖ ≤ s) →
  (∀ l : Fin L, ‖f (ρ * ex ((l : ℕ) / L))‖ ≤ ε) → ∀ z : ℂ, ‖z‖ ≤ ρ → ‖f z‖ ≤ 5 * L * ε + 4 * ρ ^ L * s
def local_analytic_sublevel_bound_1 : Prop := ∀ (m : ℕ) (D K : Set (Fin m → ℂ)) (w : (Fin m → ℂ) → ℝ), IsOpen D → IsCompact K → K ⊆ D →
  ContinuousOn w D → (∀ x ∈ D, 0 < w x) → ∃ C : ℕ, ∀ n : ℕ, ∃ E : Finset (Fin m → ℂ), ↑E ⊆ D ∧
    E.card ≤ C * (n + 1) ^ m ∧ ∀ (f : (Fin m → ℂ) → ℂ) (s : ℝ), DifferentiableOn ℂ f D → (∀ x ∈ E, f x = 0) →
      (∀ x ∈ D, ‖f x‖ ≤ s * w x ^ n) → ∀ x ∈ K, ‖f x‖ ≤ s / 2 * w x ^ n
def continuous_differential_condition_4 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∃ C : ℕ, ∀ k : ℕ,
  ∃ E : Finset (WittCoordinateLift g), ↑E ⊆ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ E.card ≤ C * (k + 1) ^ dyadic_quadratic_valuation_bound 𝔩 τ₀ ∧
    ∀ u, InvariantPeriodFunction M k u → (∀ τ ∈ E, u τ = 0) → ∀ τ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀, u τ = 0
def local_section_differentiability_condition : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → WittCoordinateLift g → ℂ), (∀ i, InvariantPeriodFunction M (b i) (u i)) → (vanishingIdeal ℂ (con_100 b u (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀))).IsPrime ∧
    ∀ q : Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1 + 1) → MvPolynomial κ ℂ, ∃ R : MvPolynomial (Fin (dyadic_quadratic_valuation_bound 𝔩 τ₀ + 1 + 1)) ℂ,
      R ≠ 0 ∧ aeval q R ∈ vanishingIdeal ℂ (con_100 b u (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀))
def signed_level_compact_cover_criterion : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ ε : ℝ, 0 < ε → ∃ K ⊆ exi_130 g, IsCompact K ∧
  ∀ T ∈ 𝒯, ∀ τ ∈ exi_130 g, ε * ‖number_field_evaluation_estimate M τ‖ ^ 4 ^ g ≤ ‖exists_bounded_eliminant_of_invariant_family M T τ‖ → τ ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) K
def differential_regularity_6 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (X : Set (WittCoordinateLift g)) τ₀ m D Φ, X ⊆ exi_130 g → AnalyticLocalSection X τ₀ m D Φ →
  (∀ u, witt_function_condition u → DifferentiableOn ℂ (fun w => u (Φ w)) D) ∧ ∀ s : ℂ, s ≠ 0 → Function.Injective
    (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (s + w 0) • number_field_evaluation_estimate M (Φ (Fin.tail w))) 0)
def smooth_continuity_condition_2 : Prop := ∀ g M 𝒯, Sig_100 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, lie_subspace_compatible 𝔩 τ₀ → ∀ (κ : Type) [Fintype κ] (b : κ → ℕ)
  (u : κ → WittCoordinateLift g → ℂ), (∀ i, InvariantPeriodFunction M (b i) (u i)) →
  let A := con_100 (Sum.elim (fun _ => 1) b) (Sum.elim (fun i τ => number_field_evaluation_estimate M τ i) u) (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)
  ∀ x ∈ zeroLocus ℂ (vanishingIdeal ℂ A), (∃ T ∈ 𝒯, ∏ i ∈ T, x (.inl i) ≠ 0) → x ∈ A
def object_condition : Prop := ∀ (m : ℕ) (κ : Type) [Fintype κ] (f : (Fin m → ℂ) → κ → ℂ) (r : ℝ), 0 < r →
  DifferentiableOn ℂ f (Metric.ball 0 r) → Function.Injective (fderiv ℂ f 0) → ∃ j : Fin m → κ,
    ∀ P : MvPolynomial (Fin m) ℂ, (∀ w ∈ Metric.ball (0 : Fin m → ℂ) r, eval (fun i => f w (j i)) P = 0) → P = 0

end SiegelGeometry
