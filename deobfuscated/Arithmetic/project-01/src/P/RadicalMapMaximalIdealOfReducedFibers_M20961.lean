import P.EvalWeightedHomogeneousScale_M94522

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 translated_modular_norm
open w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open w_arith.One (lead local_section_absolute_value_condition)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

section Hyp
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} {φ : Type}

def finite_place_matrix_condition (d : NumberFieldBoundParameters F s r) (k θ g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (A : Matrix (Fin 𝓛.s) (Fin s ⊕ Fin r) F)
    (S : Finset (FinitePlace F)) : Prop :=
  0 < k ∧ 0 < s ∧ 0 < r ∧ s + r ≤ d.K ∧ d.D + 1 ≤ d.T ∧ d.T ≤ d.W ∧ (d.K + 1) ^ d.K ≤ d.W ∧
  r * d.T + 3 ≤ θ + d.y ∧
  20 * k * (d.K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1))) ≤ d.T ∧
  d.W ≤ g ∧ 𝓛.Pol_100 g ∧ EtaleSolution 𝓛 c d.x V A ∧ (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) ≤ d.J ∧
  ∑ l, ht (d.x l) ≤ d.K * d.J ∧ ¬ exists_nonzero_vec_mul_place_bounds d.x V (d.J / k) ∧
  (∀ a l, Quo_100 ((g + 1) ^ 3) (Sum.elim c d.x) (V a l)) ∧
  local_polynomial_height_conditions d.K d.D d.W d.x d.J d.u d.infinite_place_bounds_1 d.κ₁ S ∧
  finite_place_matrix_bounds d.x V (fun w => valuative_matrix (d.κ₁ w) (d.u false)) d.ν d.L ∧ (∀ a, d.J / k < d.L a) ∧
  d.t = hom_congruence_of_trace_nondegenerate 0 2 g

def ordered_shape_condition (d : NumberFieldBoundParameters F s r) (g : ℕ) (ch : OrderedIndexShapes s r φ) : Prop :=
  (∀ f, (ch.shape f).valuation_weight_bound d.W) ∧
  (∀ κ, κ.valuation_weight_bound d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ ∧ ch.order (ch.cls κ τ) = τ) ∧
  (∀ j : Fin (s + 1), ((d.valuation_comparison_of_linear_forms (ch.π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0) ∧
  d.J ≤ hom_congruence_of_trace_nondegenerate 0 2 g * ht (d.x ch.l₁)

def radical_map_maximal_ideal_of_reduced_fibers (d : NumberFieldBoundParameters F s r) (S : Finset (FinitePlace F)) : ℝ :=
  -(∑ w ∈ S with (d.κ₁ w).kind = 1, Real.log (w (d.u false)))

def NumberFieldBoundParameters.local_exponent_sum_sub_correction (d : NumberFieldBoundParameters F s r) [Fintype φ] (ch : OrderedIndexShapes s r φ) (j : Fin (s + 1)) :
    ℝ :=
  -(∑ w : InfinitePlace F, w.mult * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch w) j).2 i i)) +
    ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)))
end Hyp

def uniform_place_bound_condition (P : ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ],
    NumberFieldBoundParameters F s r → ℕ → ℕ → ℕ → OrderedIndexShapes s r φ → Finset (FinitePlace F) → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ] (d : NumberFieldBoundParameters F s r)
    (k θ g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F) V A (S : Finset (FinitePlace F))
    (ch : OrderedIndexShapes s r φ), finite_place_matrix_condition d k θ g 𝓛 c V A S → ordered_shape_condition d g ch → P F s r φ d k θ g ch S

def is_algebraic_set : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (d : NumberFieldBoundParameters F s r)
  (V : Matrix (Fin s) (Fin s ⊕ Fin r) F), (∀ l, d.x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ d.ν = weighted_transpose d.x V * C) →
  ∃ π : ℕ → Fin (s + r) → Fin s ⊕ Fin r,
    ∀ j : Fin (s + 1), ((d.valuation_comparison_of_linear_forms (π j) j).submatrix finSumFinEquiv.symm id).det ≠ 0

def arithmetic_polynomial_degree_condition : Prop := siegel_generator_iteration_bounds → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → uniform_place_bound_condition
  fun _ _ _ _ _ _ _ d _ θ g ch _ => (d.exists_bounded_multiplicities ch).RankLevelSizeBounds d.W d.T θ (hom_congruence_of_trace_nondegenerate 0 2 g)

def is_polynomial_locus : Prop := absolute_value_comparison_1 → uniform_place_bound_condition
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_bounded_multiplicities ch).AuxiliarySizeBounds (d.specialization_at_marked_point ch e) d.D d.W d.T e d.t

def arithmetic_polynomial_height_condition : Prop := absolute_value_comparison_1 → uniform_place_bound_condition
  fun _ _ _ _ _ _ _ d _ _ _ ch _ => ∀ e, (d.exists_bounded_multiplicities ch).ScaleSeparationBounds (d.specialization_at_marked_point ch e) (· ≠ 0)

def has_projective_point_1 : Prop := siegel_generator_iteration_bounds → quot_of_size_height_bound (hom_congruence_of_trace_nondegenerate 0 1) → absolute_value_comparison_1 → uniform_place_bound_condition
  fun _ _ _ _ _ _ _ d _ _ g ch _ => ∀ e,
    (d.exists_bounded_multiplicities ch).absolute_value_predicate_condition (d.specialization_at_marked_point ch e) (ht · ≤ hom_congruence_of_trace_nondegenerate 0 2 g * d.J)

def has_affine_point : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r : ℕ) (φ : Type) [Fintype φ]
  (d : NumberFieldBoundParameters F s r) (k θ g : ℕ) (𝓛 : PointedFieldExtension (Fin s) r) (c : 𝓛.γ → F) V A
  (S : Finset (FinitePlace F)) (ch : OrderedIndexShapes s r φ), finite_place_matrix_condition d k θ g 𝓛 c V A S →
  ordered_shape_condition d g ch → ∀ e i, witt_constraint_polynomials (fun i => subst c (𝓛.ρ i)) (d.specialization_at_marked_point ch e) i = 0

def transfer_condition_2 : Prop := local_section_absolute_value_condition → absolute_value_comparison_1 → uniform_place_bound_condition
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : InfinitePlace F) i,
    w ((d.exists_bounded_multiplicities ch).eval2_pderiv_sum_smul_map (d.specialization_at_marked_point ch e) j (d.infinite_place_label_1 ch w) i) ≤ 1

def is_polynomial_constraint : Prop := local_section_absolute_value_condition → absolute_value_comparison_1 → uniform_place_bound_condition
  fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e j (w : FinitePlace F) i,
    w ((d.exists_bounded_multiplicities ch).eval2_pderiv_sum_smul_map (d.specialization_at_marked_point ch e) j (d.finite_place_index ch w) i) ≤ 1

def uniform_real_growth_condition : Prop := local_section_absolute_value_condition → absolute_value_comparison_1 → uniform_place_bound_condition
  fun F _ _ s r _ _ d _ _ _ ch S => ∀ j : Fin (s + 1), radical_map_maximal_ideal_of_reduced_fibers d S +
    finrank ℚ F * (∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.absolute_value_constant -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * logarithmic_field_height F)) ≤ d.local_exponent_sum_sub_correction ch j

def arithmetic_polynomial_evaluation_condition : Prop := uniform_place_bound_condition fun F _ _ s r _ _ d _ _ _ _ _ => ∀ j : Fin (s + 1),
  d.first ≤ j.val → ∀ R Γ : ℝ, 0 ≤ R → R ≤ 2 * d.K * d.J →
  R + ∑ k : Fin s with k.val < j.val, d.L k +
      ∑ i : Fin (s + r) with j.val ≤ i.val, d.size j i * d.absolute_value_constant -
      (((s + r) ^ 2 : ℕ) * Real.log 2 + 2 * (s + r + 1) ^ 2 * logarithmic_field_height F) ≤ Γ →
  d.J ≤ (d.T - 2 * d.local_derivation_defect j - 1 : ℕ) * Γ - (d.D + 1) * R - 10 * (d.K + 1) ^ 2 * d.J -
    d.exists_joint_modular_model j * d.absolute_value_constant

def has_nonsingular_point : Prop := local_section_absolute_value_condition → absolute_value_comparison_1 → uniform_real_growth_condition → arithmetic_polynomial_evaluation_condition → polynomial_height_bound_1 →
  uniform_place_bound_condition fun F _ _ s _ _ _ d _ _ _ ch _ => ∀ e (j : Fin (s + 1)), d.first ≤ j.val →
    finrank ℚ F * d.J ≤ place_selection_height ((d.specialization_at_marked_point ch e).β (some j)) (d.infinite_place_label_1 ch) (d.finite_place_index ch)

def arithmetic_polynomial_coefficient_condition : Prop := place_selection_height_lower_bound → uniform_place_bound_condition fun F _ _ _ _ _ _ d _ _ _ ch _ => ∀ e,
  finrank ℚ F * d.J ≤ place_selection_height ((d.specialization_at_marked_point ch e).β none) (d.infinite_place_label_1 ch) (d.finite_place_index ch)

def multivariate_height_bound : Prop := ∀ (F : Type) [Field F] [NumberField F] (K k s r W T y g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), 0 < k → 0 < s → s + r ≤ K → T ≤ W → (K + 1) ^ K ≤ W →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  (hom_congruence_of_trace_nondegenerate 0 2 g : ℝ) * (height_1 c + logarithmic_field_height F) ≤ J → k ≤ g ∧ s + r ≤ g ∧ 0 ≤ J

end w_arith.FixedDegree_1
