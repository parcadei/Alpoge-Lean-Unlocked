import P.ExistsBoundedAnnihilatorOfAeval_M58032
import P.EventuallyAndOfFieldExtensions_M17692

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

abbrev analytic_index_space (r : ℕ) := Option {p : Fin r × Fin r // p.1 ≤ p.2}
def complex_series_value (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def weight_lt_of_boundary_bound (τ : WittCoordinateLift g) (x y : power_series_order_ideal g → ℝ) : ℂ := ex (-((x ⬝ᵥ J (Fin g) ℝ *ᵥ y : ℝ) : ℂ) / 2) * complex_series_value τ (x + y)
def exi_113 (M : ℕ) (τ : WittCoordinateLift g) (y : power_series_order_ideal g → ℝ) (c : FiniteRelationWitnesses g M) : ℂ := weight_lt_of_boundary_bound τ (fun i => ((c i : ℕ) : ℝ) / M) y
def exists_bounded_conjugate_fields {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : Subfield ℂ := K ⊔ Subfield.closure {t | ∃ c₀ c, t = x c / x c₀}
def coordinate_field_relation_1 {κ κ' : Type} (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ) : Prop := ∀ c₀ c, IsAlgebraic (exists_bounded_conjugate_fields K x) (y c / y c₀)
def exi_111 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) : ℕ :=
  sSup {n | ∃ (c₀ : κ) (j : Fin n → κ), AlgebraicIndependent K fun i => x (j i) / x c₀}
def uniform_polynomial_criterion {M : ℕ} (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) (x : is_admissible_complex_matrix g r M → ℂ) : Prop :=
  (∃ T ∈ 𝒯, ∏ c ∈ T, x (none, c) ≠ 0) ∧ ∀ o, ∃ c, x (o, c) ≠ 0
def analytic_theta_bound (g M : ℕ) (c : ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ τ : WittCoordinateLift g, Med_100 c τ → ∀ y,
  Real.exp (-(C * (1 + witt_lift_scale τ))) ≤ ‖exi_113 M τ y‖ ∧ ‖exi_113 M τ y‖ ≤ C
structure Num_100 (g M : ℕ) (c : ℝ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) : Prop where
  field_tower_polynomial_criterion : Sig_100 g M 𝒯
  red : 0 < c ∧ ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ)
  base : Base g M c 𝒯
  low : analytic_theta_bound g M c
  exists_independent_descent : level_action_with_cyclotomic_multiplier g M
structure ThetaMonodromyCriterion (g r M : ℕ) (𝒯 : Finset (Finset (FiniteRelationWitnesses g M))) : Prop where
  off : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, uniform_polynomial_criterion 𝒯 (co M T)
  mono : ∃ e : ℕ, 0 < e ∧ ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → ∃ (π : analytic_index_space r → FiniteRelationWitnesses g M ≃ FiniteRelationWitnesses g M) (ζ : is_admissible_complex_matrix g r M → ℂ),
    (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ s : ℂ,
      s ^ (2 * e) = (den γ.1 T).det ^ e ∧ ∀ k, co M (arithmeticAction_1 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k
  mem : ∀ γ, γ ∈ iterated_ratio_analytic_criterion g r M ↔ laurent_series_compatible γ ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (co M T) (co M (arithmeticAction_1 γ.1 T))
  fin : ∃ G : Finset (GermExpressionBound (g + r)), ∀ γ, laurent_series_compatible γ → (∀ δ ∈ iterated_ratio_analytic_criterion g r M, γ * δ * γ⁻¹ ∈ iterated_ratio_analytic_criterion g r M) ∧
    ∃ γ' ∈ G, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ iterated_ratio_analytic_criterion g r M
  symplectic_phase_eq : ∀ γ ∈ iterated_ratio_analytic_criterion g r M, (congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests γ.1) 1 ∨ r = 0 ∧ congruent_at_prime (2 * M) (algebraic_descent_of_valuation_tests γ.1) (-1)) ∧
    ∀ i j, (M : ℤ) ∣ γ.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j))
  sep : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (co M T) (co M T') → ∃ γ ∈ iterated_ratio_analytic_criterion g r M, T' = arithmeticAction_1 γ.1 T
  scalar_eq_zero_of_tangent_relation : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ (Δ : WittCoordinateLift (g + r)) (s : ℂ), Δ.IsSymm →
    (∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) → Δ = 0
  scaled_span_pow_mul_mem : ∃ C : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ U ∈ 𝒯, ∀ X : ℝ, 2 ≤ X → ‖co M T‖ ^ 4 ^ g ≤ X * ‖∏ c ∈ U, co M T (none, c)‖ →
    (∀ o, ‖co M T‖ ≤ X * ‖fun c => co M T (o, c)‖) → ∀ i j, |(is_semisimple_ad_of_commuting T i j).im| ≤ C * Real.log X
  proper : ∀ K : Set (is_admissible_complex_matrix g r M → ℂ), IsCompact K → (∀ x ∈ K, uniform_polynomial_criterion 𝒯 x) → ∃ K' ⊆ theta_coordinate_value_pow_four_transform g r, IsCompact K' ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) K'
structure FilteredRationalSection (g r M : ℕ) (𝔲 : Sub r) where
  β : Fin (Module.finrank ℚ 𝔲) → is_admissible_complex_matrix g r M →₀ ℕ
  β' : Fin (Module.finrank ℚ 𝔲) → is_admissible_complex_matrix g r M →₀ ℕ
  deg : ∀ i, (β i).degree = (β' i).degree
  ind : ∀ S ∈ 𝔲, (∀ i, monomial_compatibility (Submodule.span ℚ {S}) (β i) (β' i)) → S = 0
def FilteredRationalSection.Pol_101 {M : ℕ} {𝔲 : Sub r} (Z : FilteredRationalSection g r M 𝔲) : Set (WittCoordinateLift (g + r)) :=
  {T ∈ theta_coordinate_value_pow_four_transform g r | ∀ i, compare_compatible_matrix_images Z.β (co M T) i ≠ 0 ∧ compare_compatible_matrix_images Z.β' (co M T) i ≠ 0}
def FilteredRationalSection.Z {M : ℕ} {𝔲 : Sub r} (Z : FilteredRationalSection g r M 𝔲) : Set (WittCoordinateLift (g + r)) :=
  {T ∈ theta_coordinate_value_pow_four_transform g r | compare_compatible_matrix_images Z.β (co M T) = compare_compatible_matrix_images Z.β' (co M T)}

def analytic_continuation_hypothesis_1 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∀ τ ∈ exi_130 g, (∀ y, exi_113 M τ y ≠ 0) ∧
  (∀ y y', HomogeneousEliminationData (exi_113 M τ y) (exi_113 M τ y') → ∃ l : power_series_order_ideal g → ℤ, y' = y + fun i => (M : ℝ) * l i) ∧
  (∀ (y η : power_series_order_ideal g → ℝ) (s : ℂ), (∀ c, HasDerivAt (fun t : ℝ => exi_113 M τ (y + t • η) c) (s * exi_113 M τ y c) 0) → η = 0) ∧
  ∀ x : FiniteRelationWitnesses g M → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ), P.IsHomogeneous k →
    (∀ y, eval (exi_113 M τ y) P = 0) → eval x P = 0) → ∃ y, HomogeneousEliminationData (exi_113 M τ y) x
def vector_submodule_of_matrix : Prop := ∀ g r, (∀ T ∈ theta_coordinate_value_pow_four_transform g r, (∀ (x : power_series_order_ideal g → ℚ) (b m : Fin r → ℚ),
    exists_bounded_rational_witness T (Sum.elim x (Sum.elim b (-m)) ∘ (spe_100 g r).symm) = weight_lt_of_boundary_bound (local_component_lifting T) (fun i => x i) (elliptic_quotient_parameter T *ᵥ fun j => m j) *
      ex ((fun j => (m j : ℂ)) ⬝ᵥ (is_semisimple_ad_of_commuting T *ᵥ (fun j => (m j : ℂ)) + fun j => (b j : ℂ)) / 2)) ∧
    (∀ y b c, c.IsSymm → exists_bounded_rational_witness (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) T) (rel_index_bound_and_finite_cover 1 b c *ᵥ y) = exists_bounded_rational_witness T y) ∧
    (∀ y, AnalyticAt ℂ (fun T' : Fin (g + r) → Fin (g + r) → ℂ => exists_bounded_rational_witness (Matrix.of T') y) T) ∧
    ∀ M k, co M T k = exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ fun j => exi_110 k.1 j) k.2 *
      ex ((fun j => (exi_110 k.1 j : ℂ)) ⬝ᵥ is_semisimple_ad_of_commuting T *ᵥ (fun j => (exi_110 k.1 j : ℂ)) / 2) ∧ co M T (none, k.2) = number_field_evaluation_estimate M (local_component_lifting T) k.2) ∧
  ∀ g₁ r₁ M, ∃ (π₁ : is_admissible_complex_matrix (g₁ + g) (r₁ + r) M → is_admissible_complex_matrix g₁ r₁ M) (π₂ : is_admissible_complex_matrix (g₁ + g) (r₁ + r) M → is_admissible_complex_matrix g r M),
    (∀ s ∈ theta_coordinate_value_pow_four_transform g₁ r₁, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ k, co M (polynomial_sum_bound s T) k = co M s (π₁ k) * co M T (π₂ k)) ∧
    ∀ k₁ k₂, k₁.1 = none ∨ k₂.1 = none → ∃ k, π₁ k = k₁ ∧ π₂ k = k₂
def polynomial_identity_condition_5 : Prop := ∀ g (c : ℝ), 0 < c → ThresholdIndexedPath fun M => analytic_theta_bound g M c
def analytic_number_field_condition_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ c 𝒯, Num_100 g M c 𝒯
def padic_complex_absolute_value_hypothesis : Prop := ∀ g (γ : GermExpressionBound g), ∃ e : power_series_order_ideal g → ℤ, (congruent_at_prime 2 γ.1 1 → e = 0) ∧ ∀ τ ∈ exi_130 g, ∃ s : ℂ, s ≠ 0 ∧
  ∀ y, complex_series_value (arithmeticAction_1 γ.1 τ) (toR (exists_derivation_over_algebraic_extension γ.1) *ᵥ y) = s * weight_lt_of_boundary_bound τ (fun i => (e i : ℝ) / 2) y
def admissible_weight : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ThetaMonodromyCriterion g r M 𝒯

def polynomial_atlas_evaluation_condition : Prop := ∀ g r σ (T T' T'' : WittCoordinateLift (g + r)) u u'' α, map_matrix_projector_formulas α → ConjugateLiftConditions σ T T' u → ConjugateLiftConditions σ (upper_half_plane_action α T) T'' u'' →
  ∃ β, map_matrix_projector_formulas β ∧ ScaledFiltrationCompatibility u u'' α β ∧ T'' = upper_half_plane_action β T'
def analytic_polynomial_condition_54 : Prop := ∀ g r, (∀ σ (T T' : WittCoordinateLift (g + r)) u, ConjugateLiftConditions σ T T' u →
    (∃ u', ConjugateLiftConditions σ.symm T' T u' ∧ ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1) ∧
    (∀ σ' T'' u', ConjugateLiftConditions σ' T' T'' u' → ConjugateLiftConditions (σ.trans σ') T T'' fun N => u' N * u N) ∧
    (∀ g₁ r₁ (s s' : WittCoordinateLift (g₁ + r₁)) u₁, ConjugateLiftConditions σ s s' u₁ → ConjugateLiftConditions σ (polynomial_sum_bound s T) (polynomial_sum_bound s' T') fun N => sum_root_multiplicity_eq_degree (u₁ N) (u N)) ∧
    ∀ r' (D : Matrix (Fin r) (Fin r') ℤ), ∃ u', ConjugateLiftConditions σ (pull (D.map Int.cast) T) (pull (D.map Int.cast) T') u' ∧
      ∀ N, algebraic_descent_of_valuation_tests (u' N) = algebraic_descent_of_valuation_tests (u N) ∧ (u' N).submatrix (spe_100 g r' ∘ .inl) (spe_100 g r' ∘ .inr ∘ .inr) =
        (u N).submatrix (spe_100 g r ∘ .inl) (spe_100 g r ∘ .inr ∘ .inr) * D) ∧
  ∀ γ : GermExpressionBound (g + r), laurent_series_compatible γ → congruent_at_prime 4 (algebraic_descent_of_valuation_tests γ.1) 1 → ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ConjugateLiftConditions (RingEquiv.refl ℂ) T (arithmeticAction_1 γ.1 T) fun _ => γ.1
def conjugate_lift_and_filtered_expansion : Prop := ∀ g r M, 0 < M → level_action_with_cyclotomic_multiplier g M → ∀ σ : ℂ ≃+* ℂ, σ (dou_100 M) = dou_100 M → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
  ∃ T' u, ConjugateLiftConditions σ T T' u ∧ F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (co M) σ T T'

def cocharacter_continuity_condition_1 : Prop := ∀ (κ : Type) [Fintype κ] (D : Set (κ → ℂ)) (𝓕 : Set ((κ → ℂ) → ℂ)), IsOpen D → IsConnected D →
  𝓕.Countable → (∀ f ∈ 𝓕, AnalyticOnNhd ℂ f D) → ∃ w ∈ D, ∀ f ∈ 𝓕, f w = 0 → ∀ w' ∈ D, f w' = 0
def dimension_le_of_analytic_cover : Prop := ∀ (K : Subfield ℂ) (e f : ℕ) (𝒴 : Set (Set (Fin e → ℂ))), Countable K → 𝒴.Countable →
  (∀ Y ∈ 𝒴, ∃ f' ≤ f, ∃ (D : Set (Fin f' → ℂ)) (φ : (Fin f' → ℂ) → Fin e → ℂ), AnalyticOnNhd ℂ φ D ∧ Y = φ '' D) →
  (∀ t, AlgebraicIndependent K t → t ∈ ⋃₀ 𝒴) → e ≤ f
def weierstrass_rational_function_3 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (K : Subfield ℂ) (x : κ → ℂ) (y : κ' → ℂ), x ≠ 0 → y ≠ 0 →
  (∀ c₀, x c₀ ≠ 0 → ∀ n, n ≤ exi_111 K x ↔ ∃ j : Fin n → κ, AlgebraicIndependent K fun i => x (j i) / x c₀) ∧
  exi_111 K x + exi_111 (exists_bounded_conjugate_fields K x) y = exi_111 K y + exi_111 (exists_bounded_conjugate_fields K y) x ∧ (coordinate_field_relation_1 K x y ↔ exi_111 (exists_bounded_conjugate_fields K x) y = 0) ∧
  ∀ K', K ≤ K' → exi_111 K' x ≤ exi_111 K x ∧ ((∀ t ∈ K', IsAlgebraic K t) → exi_111 K' x = exi_111 K x)
def complex_function_growth_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
  exi_111 (exists_bounded_conjugate_fields F.Alg_100 (number_field_evaluation_estimate M (local_component_lifting T))) (co M T) + sd (local_component_lifting T) ≤ dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule T) T
def algebraic_ratio_approximation : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, SmallRangeSequence 𝔥 T →
  T ∈ closure {T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.Alg_100}
def intermediate_field_matrix_condition_8 : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (𝔥 : Lie (g + r)) T, SmallRangeSequence 𝔥 T →
  (∀ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, exi_111 F.Alg_100 (co M T') ≤ dyadic_quadratic_valuation_bound 𝔥 T) ∧ (∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, exi_111 F.Alg_100 (co M T') = dyadic_quadratic_valuation_bound 𝔥 T ∧
    analytic_sequence_of_auxiliary_hypotheses 𝔥 T ⊆ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) F.Alg_100 T') ∧ F.ideal_locus_condition (co M) F.Alg_100 (analytic_sequence_of_auxiliary_hypotheses 𝔥 T) ∧
  ∀ x, uniform_polynomial_criterion 𝒯 x → (∀ k (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ), P.IsHomogeneous k →
    (∀ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, eval (co M T') P = 0) → eval x P = 0) → ∃ T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T, HomogeneousEliminationData (co M T') x
def uniform_valuative_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → (∃ h_arg_14064, F.ProjectiveImageCriterion (theta_coordinate_value_pow_four_transform g r) (co M) h_arg_14064) ∧ F.ideal_locus_condition (co M) F.Alg_100 (theta_coordinate_value_pow_four_transform g r)
def polynomial_atlas_analytic_regularity : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : dist_le_of_observable_family_close g r M 𝔲),
  (∃ 𝒮 : Set (FilteredRationalSection g r M 𝔲), 𝒮.Finite ∧ ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∃ Z ∈ 𝒮, T ∈ Z.Pol_101) ∧ ∀ Z : FilteredRationalSection g r M 𝔲, ∀ T ∈ Z.Pol_101,
    analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ⊆ Z.Pol_101 ∧ (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ∩ Z.Z).Countable ∧ (T ∈ Z.Z → coordinate_field_relation_1 ⊥ (D.θ T) (co M T)) ∧
    ∃ S : (Fin (g + r) → Fin (g + r) → ℂ) → Fin r → Fin r → ℂ, AnalyticAt ℂ S T ∧
      ∀ᶠ T' : WittCoordinateLift (g + r) in 𝓝[theta_coordinate_value_pow_four_transform g r] T, Matrix.of (S T') ∈ extend_matrix_subspace ℂ 𝔲 ∧ T' + idempotent_glue_mul g (Matrix.of (S T')) ∈ Z.Z
def valuation_family_scalar_condition : Prop := ∀ g r M c 𝒯, Num_100 g M c 𝒯 → ∀ (𝔲 : Sub r) (D : dist_le_of_observable_family_close g r M 𝔲), F.ideal_locus_condition D.θ F.Alg_100 (theta_coordinate_value_pow_four_transform g r) ∧
  (∀ (K : Subfield ℂ), F.complex_point_set D.θ K ⊆ F.complex_point_set (co M) K ∧ (∀ W, F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ K) W ↔
    F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set (co M) K) W ∧ ∀ T ∈ W, analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ⊆ W) ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, exi_111 K (D.θ T) ≤ exi_111 K (co M T) ∧ exi_111 K (co M T) ≤ exi_111 K (D.θ T) + Module.finrank ℚ 𝔲 ∧
      (IsAlgClosed K → F.dim (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family (D.exists_column_choice_for_det_product K T) = exi_111 K (D.θ T)) ∧
      (analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T ⊆ F.exists_column_choice_for_det_product (theta_coordinate_value_pow_four_transform g r) (co M) K T → exi_111 K (co M T) = exi_111 K (D.θ T) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, laurent_series_compatible γ → F.SubspaceCorrespondence (theta_coordinate_value_pow_four_transform g r) D.exists_valuation_comparison_family fun T T' => T ∈ theta_coordinate_value_pow_four_transform g r ∧ T' = arithmeticAction_1 γ.1 T
def paired_principal_open_realization : Prop := ∀ g, ThresholdIndexedPath fun M => ∀ r (𝔮 𝔟 h_arg_4013 : Lie (g + r)) admissible_subobject (a a' : WittCoordinateLift (g + r)), LieSubalgebraReduction 𝔮 𝔟 h_arg_4013 admissible_subobject → SmallRangeSequence 𝔮 a →
  a' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 a → SmallRangeSequence h_arg_4013 a' →
    (∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) (D₁ : dist_le_of_observable_family_close g r M admissible_subobject), bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → coordinate_field_relation_1 F.Alg_100 (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.Alg_100) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ theta_coordinate_value_pow_four_transform g r, ∀ p' ∈ theta_coordinate_value_pow_four_transform g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ iterated_ratio_analytic_criterion g r M, ∃ γ' ∈ iterated_ratio_analytic_criterion g r M, SmallRangeSequence 𝔮 (arithmeticAction_1 γ.1 p) ∧ SmallRangeSequence h_arg_4013 (arithmeticAction_1 γ'.1 p') ∧ arithmeticAction_1 γ'.1 p' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (arithmeticAction_1 γ.1 p)
end is_admissible_matrix
