import P.EvalWeightedHomogeneousScale_M33132
import P.ValuativeRankOneBounds_M81933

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

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField w_arith.V.CoprimeSumHypotheses w_arith.RelativeForm_1
open w_arith.One (local_section_absolute_value_condition)

theorem height_estimate_of_nonsingular_point (hz : polynomial_height_condition_14) (hh : is_absolutely_irreducible)
    (hb : multivariate_height_bound) (hfc : is_algebraic_set) (hn : arithmetic_polynomial_degree_condition) (hfi : is_polynomial_locus)
    (hu : arithmetic_polynomial_height_condition) (he : has_projective_point_1) (hrel : has_affine_point) (hinf : transfer_condition_2)
    (hfin : is_polynomial_constraint) (height_one_of_maximal_1 : has_nonsingular_point) (hg : uniform_real_growth_condition) (hm : arithmetic_polynomial_evaluation_condition)
    (hx : polynomial_height_bound_1) (product_index_transfer : arithmetic_polynomial_coefficient_condition) (h_loc_15568 : place_selection_height_lower_bound) : number_field_polynomial_bound_9 := by
  intro hF hB hBD hQ hP hD hC F _ _ K k s r D W T θ y g 𝓛 c x V A J u infinite_place_bounds_1 κ₁ S ν L hk hs hK h_loc_10976
    h_loc_15266 hKW hθ hT h_le_8422 hL h_loc_14065 blo_104 hxJ intermediate_field_valuation_condition_holds_3 h_loc_1771 h_le_4109 stable_subspace_of_commuting_span h_loc_21788
  obtain ⟨h_lt_130, hsg, h_loc_16021⟩ := hb F K k s r W T y g 𝓛.γ c J hk hs hK h_loc_15266 hKW hT h_le_8422 blo_104
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (hz F s x V (J / k) hs (div_nonneg h_loc_16021 (Nat.cast_nonneg _)) h_loc_14065.ne_zero h_loc_14065.dual)
      intermediate_field_valuation_condition_holds_3
  obtain ⟨l₁, hl₁⟩ := hh hF hBD hQ F k s r g 𝓛 c x V A J hk hs h_lt_130 hsg h_loc_14065 h_loc_1771 blo_104 intermediate_field_valuation_condition_holds_3
  let d : NumberFieldBoundParameters F s r := ⟨K, D, W, T, y, hom_congruence_of_trace_nondegenerate 0 2 g, J, x, ν, L, u, infinite_place_bounds_1, κ₁⟩
  obtain ⟨π, hπ⟩ := hfc F s r d V h_loc_14065.ne_zero h_loc_14065.dual stable_subspace_of_commuting_span.1
  obtain ⟨φ, hφ, κ, τ, hcard, h_loc_1720, hsurj⟩ := hC s r K W hs hK hKW
  classical
  have h_loc_11874 : (⟨0, false, 0, .inl ⟨0, hs⟩⟩ : ValuativeRankOneBounds (Fin s ⊕ Fin r)).valuation_weight_bound W :=
    ⟨fun _ => by simp, fun _ => rfl, fun h => absurd h (by simp)⟩
  have eva_108 : Nonempty φ := ⟨(hsurj _ h_loc_11874 fun _ => finSumFinEquiv.symm).choose⟩
  let cls : ValuativeRankOneBounds (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ :=
    fun κ' τ' => if h : κ'.valuation_weight_bound W then (hsurj κ' h τ').choose else Classical.choice eva_108
  let ch : OrderedIndexShapes s r φ := ⟨π, l₁, κ, τ, cls⟩
  have hp : finite_place_matrix_condition d k θ g 𝓛 c V A S :=
    ⟨hk, hs, hr, hK, h_loc_10976, h_loc_15266, hKW, hθ, hT, h_le_8422, hL, h_loc_14065, blo_104, hxJ, intermediate_field_valuation_condition_holds_3, h_loc_1771, h_le_4109, stable_subspace_of_commuting_span, h_loc_21788,
      rfl⟩
  have hc : ordered_shape_condition d g ch := by
    refine ⟨h_loc_1720, fun κ' h τ' => ?_, hπ, hl₁⟩
    have h_mem_1036 : cls κ' τ' = (hsurj κ' h τ').choose := by
      have h' : κ'.valuation_weight_bound W := h
      simp only [cls]
      split_ifs
      rfl
    show κ (cls κ' τ') = κ' ∧ τ (cls κ' τ') = τ'
    rw [h_mem_1036]
    exact (hsurj κ' h τ').choose_spec
  refine ⟨φ, hφ, d.exists_bounded_multiplicities ch, hcard, hn hF hQ F s r φ d k θ g 𝓛 c V A S ch hp hc, fun e =>
    ⟨d.specialization_at_marked_point ch e, d.infinite_place_label_1 ch, d.finite_place_index ch, rfl,
      hfi hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, hu hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      he hF hQ hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hrel F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hinf hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e,
      hfin hP hD F s r φ d k θ g 𝓛 c V A S ch hp hc e, fun j hj => ?_⟩⟩
  cases j with
  | none => exact product_index_transfer h_loc_15568 F s r φ d k θ g 𝓛 c V A S ch hp hc e
  | some j' => exact height_one_of_maximal_1 hP hD hg hm hx F s r φ d k θ g 𝓛 c V A S ch hp hc e j' (hj j' rfl)

end w_arith.FixedDegree_1

end

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

def arithmetic_polynomial_evaluation_of_core : Prop := siegel_generator_iteration_bounds → arithmetic_polynomial_evaluation_condition

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1
open w_arith.V.CoprimeSumHypotheses

def infinite_place_coordinate_bound_1 : Prop := siegel_generator_iteration_bounds → transfer_condition_2

def infinite_place_coordinate_hypothesis : Prop := siegel_generator_iteration_bounds → uniform_real_growth_condition

def core_conclusion : Prop := siegel_generator_iteration_bounds → has_nonsingular_point

end w_arith.FixedDegree_1

namespace w_arith.FixedDegree_1

theorem height_bound_of_absolute_irreducibility (hz : polynomial_height_condition_14) (hh : is_absolutely_irreducible)
    (hb : multivariate_height_bound) (hfc : is_algebraic_set) (hn : arithmetic_polynomial_degree_condition) (hfi : is_polynomial_locus)
    (hu : arithmetic_polynomial_height_condition) (he : has_projective_point_1) (hrel : has_affine_point) (hinf : infinite_place_coordinate_bound_1)
    (hfin : is_polynomial_constraint)
    (height_one_of_maximal_1 : core_conclusion) (hg : infinite_place_coordinate_hypothesis) (hm : arithmetic_polynomial_evaluation_of_core) (hx : polynomial_height_bound_1)
    (product_index_transfer : arithmetic_polynomial_coefficient_condition) (h_loc_15568 : place_selection_height_lower_bound) : number_field_polynomial_bound_9 := fun hF =>
  height_estimate_of_nonsingular_point hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (height_one_of_maximal_1 hF) (hg hF) (hm hF) hx product_index_transfer h_loc_15568 hF

end w_arith.FixedDegree_1

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

def uniform_log_height_bound (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      number_field_bound B k

def explicit_uniform_log_height_bound : Prop := ∀ r n : ℕ,
  uniform_log_height_bound r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def number_field_log_bound_5 : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d
  3)) →
  generator_and_evaluation_height_bounds → number_field_absolute_value_bound_2 → explicit_uniform_log_height_bound

theorem sharp_fixed_degree_of_log_bound (h : explicit_uniform_log_height_bound) : SharpInequalityFixedDegree_1 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [number_field_bound, log_discriminant, discr_rat] using this

end w_arith.FixedDegree_1

end

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
  w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

def log_height_bound_1 (d : ℕ) : ℕ := 8 * (d + 3) + 1460 * (d + 11)

def log_height_bound_2 (d L : ℕ) : ℕ := hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ (L + 8 * (d + 3)))

def recursive_bound_with_fourfold_iterate (d n L : ℕ) : ℕ := hei_104 (w_arith.One.degree_cutoff d ^ 3) (2 * (n + 2)) (L + 8
  * (d + 3)) d

def recursive_height_bound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => hom_congruence_of_trace_nondegenerate d 3 (2 ^ 2 ^ L)
  | s + 1, L => 2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L * (log_height_bound_2 d L + 1) ^ (d + 1) *
      recursive_height_bound d n s (L + log_height_bound_1 d)

def iterated_height_bound (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, L => max (2 ^ recursive_bound_with_fourfold_iterate d n L) (iterated_height_bound d n s (L + log_height_bound_1 d))

def log_bound_mono_2 : Prop := ∀ (σ : Type) (r : ℕ) (𝓛 : PointedFieldExtension σ r) (g g' : ℕ), g ≤ g' → 𝓛.Pol_100 g →
  𝓛.Pol_100 g'

def exists_normalized_presentation : Prop := ∀ (k : Type) [Field k] [NumberField k] (d : ℕ), ∃ (𝓛 : PointedFieldExtension (Fin d) 0)
  (c : 𝓛.γ → k),
  𝓛.s = d ∧ 𝓛.Pol_100 0 ∧ height_1 c = 1 ∧ ∀ a, coordinate_polynomial_relations 𝓛 c a

def recursive_degree_number_field_log_condition : Prop := ∀ d b : ℕ, b ≤ hom_congruence_of_trace_nondegenerate d 3 b

def number_field_log_condition : Prop := ∀ d b b' : ℕ, b ≤ b' → hom_congruence_of_trace_nondegenerate d 3 b ≤ hom_congruence_of_trace_nondegenerate d 3 b'

def log_height_power_double_exp_bound : Prop := ∀ d L : ℕ, (log_height_bound_2 d L + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (L + log_height_bound_1 d)

def logarithmic_height_condition : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra
  k F]
  (d n L s : ℕ) (x₀ : F) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s + 1 → 𝓛.Pol_100 (2 ^ 2 ^ L) → coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  (2 ^ 2 ^ recursive_bound_with_fourfold_iterate d n L : ℕ) * (height_1 c + number_field_bound (2 ^ recursive_bound_with_fourfold_iterate d n L) k) ≤
    ht x₀ →
  ∃ (h_loc_4366 : PointedFieldExtension (Fin d) 0) (c' : h_loc_4366.γ → k), h_loc_4366.s = s ∧ h_loc_4366.Pol_100 (2 ^ 2 ^ (L + log_height_bound_1 d)) ∧
    coordinate_polynomial_relations h_loc_4366 c' (projective_coefficient_polynomial k d x₀) ∧ height_1 c' ≤ ((log_height_bound_2 d L + 1) ^ (d + 1) : ℕ) *
      height_1 c

def height_threshold_contradiction : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
  [Algebra k F]
  (d n s L : ℕ) (x₀ : F) (𝓛 : PointedFieldExtension (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 →
  𝓛.s = s → 𝓛.Pol_100 (2 ^ 2 ^ L) → coordinate_polynomial_relations 𝓛 c (projective_coefficient_polynomial k d x₀) → d + n + 2 ≤ L →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ →
  (recursive_height_bound d n s L : ℝ) * (height_1 c + number_field_bound (iterated_height_bound d n s L) k) ≤ ht x₀ → False

def height_threshold_of_radical_gap : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (x₀ : F) (Y : ℝ), 0 ≤
  Y →
  (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x₀ + Real.log |(discr F : ℝ)| / finrank ℚ F) + Y < ht x₀ →
  ht x₀ / (n + 2) ≤ exists_large_parameter_threshold x₀ ∧ Y < ht x₀

def logarithmic_height_condition_7 : Prop := ∀ r n : ℕ,
  uniform_log_height_bound r n (2 * recursive_height_bound r n r (r + n + 2)) (iterated_height_bound r n r (r + n + 2))

def logarithmic_comparison_condition : Prop := ∀ d n s L : ℕ,
  recursive_height_bound d n s L ≤ 2 ^ 2 ^ (recursive_bound_with_fourfold_iterate d n (L + (s + 1) * log_height_bound_1 d) + s + 2)

def iterated_height_le_exp_recursive_degree : Prop := ∀ d n s L : ℕ, iterated_height_bound d n s L ≤ 2 ^ recursive_bound_with_fourfold_iterate d n (L + s *
  log_height_bound_1 d)

def log_height_principle : Prop := ∀ d n : ℕ, 1 ≤ d →
  recursive_bound_with_fourfold_iterate d n (d + n + 2 + (d + 1) * log_height_bound_1 d) + d + 3 ≤ (d + 3).factorial ^ 160 * (n
    + 2) ^ 2

def recursive_bound_extensive_of_core : Prop := siegel_generator_iteration_bounds → recursive_degree_number_field_log_condition
def recursive_bound_monotone_of_core : Prop := siegel_generator_iteration_bounds → number_field_log_condition
def logarithmic_growth_condition_2 : Prop := siegel_generator_iteration_bounds → log_height_power_double_exp_bound
def fixed_degree_log_reduction : Prop := number_field_extension_condition_5 → effective_faltings_coset_bound_candidate → number_field_absolute_value_bound_2 → recursive_degree_number_field_log_condition → log_height_power_double_exp_bound →
  log_bound_mono_2 → logarithmic_height_condition
def number_field_log_condition_6 : Prop := number_field_extension_condition_5 → recursive_degree_number_field_log_condition → logarithmic_height_condition → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d 3)) →
  generator_and_evaluation_height_bounds → height_threshold_contradiction
def log_height_bound_condition : Prop := number_field_extension_condition_5 → exists_normalized_presentation → log_bound_mono_2 → height_threshold_of_radical_gap →
  height_threshold_contradiction →
  logarithmic_height_condition_7
def uniform_log_bound_condition : Prop := number_field_log_condition → log_height_power_double_exp_bound → logarithmic_comparison_condition
def logarithmic_approximation_condition : Prop := number_field_extension_condition_5 → logarithmic_height_condition_7 → logarithmic_comparison_condition → iterated_height_le_exp_recursive_degree →
  log_height_principle →
  explicit_uniform_log_height_bound

end w_arith.FixedDegree_1

end
