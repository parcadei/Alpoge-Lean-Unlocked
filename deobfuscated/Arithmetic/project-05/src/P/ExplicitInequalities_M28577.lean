module
public import P.PoleBoundData_M68380

@[expose] public section

namespace w_arith.log_derivative_unit_det_criterion
def valuation_growth_function : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound_1
def valuation_growth_bound_1 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound
end w_arith.log_derivative_unit_det_criterion

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights

def valuation_error_condition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), height_pair_condition_1 g P T m k f → (∀ i, P.is_regular_differential m k (f i)) →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def valuation_subalgebra_condition (E : FinitelyIndexedField) (O : ValuationSubring E.K) (L : Set E.K) (g : ℕ) {ι : Type} (ξ : ι → E.K)
    (R : Subalgebra ℚ E.K) : Prop :=
  R.FG ∧ (∀ r ∈ R, r ∈ O) ∧ (∀ s ∈ L, Alg_102 g E.y s → s ∈ O → s ∈ R) ∧
    ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) →
      (∀ r ∈ R, IsIntegral R (D r)) ∧ ∀ s ∈ L, Alg_102 g E.y s → IsIntegral R (D s / s)

def log_deriv_valuation_le_one_of_test_element : Prop := ∀ (K : Type) [Field K] [CharZero K] (v : Valuation K (WithZero (Multiplicative ℤ)))
  (R B : Subalgebra ℚ K), R ≤ B → (∀ b ∈ B, v b ≤ 1) → (∀ b ∈ B, IsIntegral R b) →
  (∀ x, v x = 1 → ∃ a ∈ B, ∃ b ∈ B, v b = 1 ∧ x * b = a) → ∀ d : Derivation ℚ K K, (∀ r ∈ R, v (d r) ≤ 1) →
  (∃ N, ∀ b ∈ B, v (d b) ≤ N) → ∀ q : K, q ≠ 0 → v q < 1 → v (d q / q) ≤ 1 → ∀ x : K, v (d x / x) ≤ 1
def rational_subalgebra_criterion (Q : ∀ (K : Type) [Field K] [CharZero K], Subalgebra ℚ K → Prop) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) (D : Derivation ℚ K K) (H x : K) (N : ℕ), Q K R → R.FG →
    (∀ r ∈ R, IsIntegral R (D r)) → H ∈ R → H ≠ 0 → IsIntegral R (D H / H) → IsAlgebraic R x →
      IsIntegral R (H ^ N * (D x / x)) → IsIntegral R (D x / x)
def rational_subalgebra_condition (K : Type) [Field K] [CharZero K] (R : Subalgebra ℚ K) : Prop :=
  (⊤ : IntermediateField ℚ K).FG ∧ ∀ x : K, IsAlgebraic R x

variable (G : ℕ → ℕ)

def linear_valuation_error_bound : Prop := valuation_error_condition (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def coset_valuation_error_bound : Prop := valuation_error_condition (faltings_coset_bound G) fun g m d L => m * (L / d) + G (g + d)
def arithmetic_valuation_comparison : Prop :=
  uniform_height_error_bound (fun _ P m f => ∀ i, P.is_regular_differential m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def valuation_compatibility_condition_3 : Prop :=
  uniform_height_error_bound (fun _ P m f => ∀ i, P.is_regular_differential m 0 (f i)) G (faltings_coset_bound G) fun g d L => G g * (L / d) + G (g + d)
def arithmetic_valuation_condition_6 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  height_index_condition g P T → (∀ i, P.is_regular_differential m k (f i)) → MatrixNormConvexity (G g) P m k f

def bombieri_lang_conjecture_3 : Prop := ∀ (E : FinitelyIndexedField) (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ] (c : γ → E.K)
  (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.Inv_100 g c → valuation_subalgebra_condition E O (gen c) (G g) ξ R →
    ∃ R', valuation_subalgebra_condition E O {x | IsAlgebraic (gen c) x} g ξ R'
def exists_algebraic_shift_for_valuation_subalgebra : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (γ ι : Type) [Fintype γ]
  (c : Option γ → E.K) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), (∀ q : ℚ, (q : E.K) ∈ O) → E.Inv_100 g c →
    Transcendental (gen (c ∘ some)) (c none) → valuation_subalgebra_condition E O {x | IsAlgebraic (gen (c ∘ some)) x} (G g) ξ R →
      ∃ α R', IsAlgebraic (gen (c ∘ some)) α ∧ Alg_102 (G g) E.y (c none - α) ∧
        valuation_subalgebra_condition E O (gen c) g (fun o : Option ι => o.elim (c none - α) ξ) R'
def log_derivative_mem_valuation_subring : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ),
  (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    ∃ (ι : Type) (_ : Finite ι) (ξ : ι → E.K) (R : Subalgebra ℚ E.K), IsTranscendenceBasis ℚ ξ ∧
      (∀ j, Alg_102 (G g) E.y (ξ j)) ∧ valuation_subalgebra_condition E O Set.univ g ξ R
def log_deriv_mem_valuation_ring : Prop := ∀ (E : FinitelyIndexedField) [IsAlgClosed E.K] (O : ValuationSubring E.K) (g : ℕ) (A : Set E.K) (h u s s' : E.K)
  (N : ℕ) (D : Derivation ℚ E.K E.K), (∀ q : ℚ, (q : E.K) ∈ O) → IsTranscendenceBasis ℚ E.y → Fintype.card E.τ ≤ g →
    (∀ a ∈ insert h A, Alg_102 g E.y a ∧ a ∈ O) → h ≠ 0 → O.valuation s = 1 → O.valuation s' = 1 →
    (∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ Algebra.adjoin ℚ A) →
      derivation_size_condition E O False D Set.univ (G g) → D u / u ∈ O

def arithmetic_valuation_condition_27 : Prop := FieldExtensionData.valuation_unit_ratio_representation → log_deriv_valuation_le_one_of_test_element → rational_subalgebra_criterion rational_subalgebra_condition
def number_field_valuation_condition_120 : Prop := rational_subalgebra_criterion rational_subalgebra_condition → rational_subalgebra_criterion fun _ _ _ _ => True
def valuation_extension_reduction_1 : Prop := (rational_subalgebra_criterion fun _ _ _ _ => True) → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G →
  minpoly_degree_and_coeff_size_bounds G → bombieri_lang_conjecture_3 G'
def local_valuation_of_lift_and_global_bounds : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → bounded_factorization_over_generated_field G → exists_algebraic_shift_for_valuation_subalgebra G'
def number_field_local_condition_10 : Prop := ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G → bombieri_lang_conjecture_3 G → exists_algebraic_shift_for_valuation_subalgebra G → log_derivative_mem_valuation_subring G'
def valuation_estimate_condition_1 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → (rational_subalgebra_criterion fun _ _ _ _ => True) →
  ∀ G, log_derivative_mem_valuation_subring G → log_deriv_mem_valuation_ring G
def valuation_reduction_condition_6 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  adapted_basis_valuation_condition G → differential_point_height_condition G → log_deriv_mem_valuation_ring G → arithmetic_valuation_condition_6 G'
def valuation_bounds_of_height_lift : Prop := ∀ G L G', Lift G G' → (∀ b, L b ≤ G b) → arithmetic_valuation_condition_6 G →
  (height_comparison_principle L → linear_valuation_error_bound G') ∧ (degree_height_condition_1 L → coset_valuation_error_bound G') ∧
    (bombieri_lang_height_condition_5 L → arithmetic_valuation_comparison G') ∧ (bombieri_lang_height_condition_1 L → valuation_compatibility_condition_3 G')

structure WittHomogeneityHypotheses : Prop where
  pole : FieldExtensionData.valuation_unit_ratio_representation
  dual : FieldExtensionData.valuation_compatibility_with_absolute_values
  ext : FieldExtensionData.absolute_value_valuation_condition_1
  global_valuation_condition_holds_1 : arithmetic_field_condition_3
  root : number_field_absolute_value_comparison_1
  minpoly : archimedean_bound_2
  factor : local_absolute_value_condition_3
  is_algebraic_of_is_integral_adjoin : ∀ G G', theta_locus_at 1 G G' → Pol_100.EquivariantRadialContraction G → alg_size_bound_of_polynomial_root G → minpoly_degree_and_coeff_size_bounds G → differential_point_height_condition G'
  computable_prime_zero_specialization : bombieri_lang_height_conjecture

structure ModelLiftingPrinciples : Prop where
  place : log_deriv_valuation_le_one_of_test_element
  finite : arithmetic_valuation_condition_27
  pole : number_field_valuation_condition_120
  is_algebraic_of_is_integral_adjoin : valuation_extension_reduction_1
  simple : local_valuation_of_lift_and_global_bounds
  model : number_field_local_condition_10
  unit : valuation_estimate_condition_1
  norm_convexity : valuation_reduction_condition_6
  independence_bounds_of_model_lifting_jump : valuation_bounds_of_height_lift

variable {G} in
theorem stable_lift_family_of_contraction (k : WittHomogeneityHypotheses) (s : ModelLiftingPrinciples) (h₀ : Num_100 G) (exists_bihomogeneous_coordinates : StableLiftFamily G Pol_100.EquivariantRadialContraction) :
    StableLiftFamily (jump_1 (jump_1 G))^[99 ^ 1] arithmetic_valuation_condition_6 := by
  replace exists_bihomogeneous_coordinates : StableLiftFamily G^[99 ^ 0] Pol_100.EquivariantRadialContraction := exists_bihomogeneous_coordinates
  have h₁ := h₀.jump_1
  have h₂ := h₁.jump_1
  have valuation_eq_uniformizer_pow_2 := s.pole (s.finite k.pole s.place)
  have ce := h₀.stable_lift_family_succ 0 fun _ h => k.global_valuation_condition_holds_1 _ _ h
  have transformed_chart_value := h₀.stable_lift_family_succ 0 fun _ h => k.root _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have m768693 := h₀.stable_lift_family_succ 0 fun _ h => k.minpoly _ _ h (exists_bihomogeneous_coordinates.at h₀ 0)
  have fa := h₀.stable_lift_family_succ 1 fun _ h => k.factor _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (transformed_chart_value.at h₀ 1)
  have al := h₀.stable_lift_family_succ 1 fun _ h => s.is_algebraic_of_is_integral_adjoin valuation_eq_uniformizer_pow_2 _ _ h (exists_bihomogeneous_coordinates.at h₀ 1) (ce.at h₀ 1) (m768693.at h₀ 1)
  have is_term_sum := h₀.stable_lift_family_succ 2 fun _ h => s.simple _ _ h (exists_bihomogeneous_coordinates.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have local_congruence_of_intertwining := h₁.stable_lift_of_theta_locus fun _ h => s.model _ _ h ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((is_term_sum.next h₀).at h₁ 0)
  have norm_bound_operator_action := h₁.stable_lift_of_theta_locus fun _ h => k.is_algebraic_of_is_integral_adjoin _ _ h ((exists_bihomogeneous_coordinates.next h₀).at h₁ 0) ((transformed_chart_value.next h₀).at h₁ 0)
    ((m768693.next h₀).at h₁ 0)
  exact h₂.stable_lift_family_succ 0 fun _ h => s.norm_convexity k.dual k.ext _ _ h (((exists_bihomogeneous_coordinates.next h₀).next h₁).at h₂ 0)
    (((ce.next h₀).next h₁).at h₂ 0) (norm_bound_operator_action.at h₂ 0) (s.unit k.dual k.ext valuation_eq_uniformizer_pow_2 _ (local_congruence_of_intertwining.at h₂ 0))

variable {G} in
theorem valuation_transfer_of_stable_lifts (k : WittHomogeneityHypotheses) (s : ModelLiftingPrinciples) (h₀ : Num_100 G) (exists_bihomogeneous_coordinates : StableLiftFamily G Pol_100.EquivariantRadialContraction) : arithmetic_valuation_condition_6 (jump_1^[3] G) ∧
    (height_comparison_principle (jump_1 G) → linear_valuation_error_bound (jump_1^[3] G)) ∧ (degree_height_condition_1 (jump_1 G) → coset_valuation_error_bound (jump_1^[3] G)) ∧
    (bombieri_lang_height_condition_5 (jump_1 G) → arithmetic_valuation_comparison (jump_1^[3] G)) ∧
    (bombieri_lang_height_condition_1 (jump_1 G) → valuation_compatibility_condition_3 (jump_1^[3] G)) := by
  have fr := stable_lift_family_of_contraction k s h₀ exists_bihomogeneous_coordinates
  have three : ∀ f : (ℕ → ℕ) → ℕ → ℕ, f^[3] G = f (f (f G)) := fun _ => rfl
  rw [three]
  have h₁ := h₀.jump_1
  have low := h₁.le_jump_of_two_iterate_bounds
  have h₂ := h₁.jump_1
  generalize jump_1 (jump_1 G) = H at fr low h₂
  exact ⟨fr _ (h₂.iterate_pow_le_jump (by norm_num)),
    s.independence_bounds_of_model_lifting_jump _ _ _ (h₂.lift_iterate_of_prime_power_window 1 (h₂.iterate_pow_le_jump (by norm_num)))
      (fun b => (low b).trans (h₂.polynomial_cost_le_iterate (i := 0) (by norm_num) b)) (fr.at h₂ 1)⟩

def ExplicitInequalities_1 : Prop := (Computable valuation_growth_function ∧ arithmetic_valuation_condition_6 valuation_growth_function ∧ linear_valuation_error_bound valuation_growth_function ∧ arithmetic_valuation_comparison valuation_growth_function) ∧
  Computable valuation_growth_bound_1 ∧ coset_valuation_error_bound valuation_growth_bound_1 ∧ valuation_compatibility_condition_3 valuation_growth_bound_1

theorem explicit_inequalities_of_lifting (k : WittHomogeneityHypotheses) (s : ModelLiftingPrinciples) (weak : derivation_valuation_condition) (height_bound_of_log_estimate : NumberFieldProjectiveHeights.weighted_order_bound) (w : computable_field_condition) (e : computable_field_condition_1) :
    ExplicitInequalities_1 := by
  have three : ∀ {H : ℕ → ℕ}, Computable H → Computable (jump_1^[3] H) := fun h =>
    k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ (k.computable_prime_zero_specialization _ h))
  have a := valuation_transfer_of_stable_lifts k s w.1 fun _ h => (w.2.2 _ h).stable_lift_resolution_of_section_frames.1
  have b := valuation_transfer_of_stable_lifts k s e.1 fun _ h => (e.2.2 _ h).weak.stable_lift_resolution_of_section_frames.1
  unfold derivation_valuation_condition weierstrass_scale at weak
  unfold NumberFieldProjectiveHeights.weighted_order_bound height_growth_bound at height_bound_of_log_estimate
  unfold ExplicitInequalities_1 valuation_growth_function valuation_growth_bound_1
  exact ⟨⟨three w.2.1, a.1, a.2.1 weak.2.1, a.2.2.2.1 weak.2.2.1⟩, three e.2.1, b.2.2.1 height_bound_of_log_estimate.2.1, b.2.2.2.2 height_bound_of_log_estimate.2.2⟩

end w_arith.log_derivative_unit_det_criterion
