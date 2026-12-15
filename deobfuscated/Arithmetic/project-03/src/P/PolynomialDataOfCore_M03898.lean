module
public import P.AevalBivariateReduction_M53450
public import P.PolynomialReconstructionConditions_M79224
public import P.LocalFactorCongruence_M41602
public import P.OrderAtPlaceEqZero_M21709

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.FilteredRationalSection → k[X][Y]}

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem homogeneous_eval_div_2 (d : ℕ) (q : k[X][Y]) (a b c t : K) (ht : t ≠ 0) :
    polynomial_map_of_coefficients d q (a / t) (b / t) (c / t) = polynomial_map_of_coefficients d q a b c / t ^ d := by
  simp only [polynomial_map_of_coefficients, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
  have e : t ^ d = t ^ i * t ^ j * t ^ (d - i - j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have := Finset.mem_range.1 hj
    have := Finset.mem_range.1 hi
    omega
  rw [e, div_pow, div_pow, div_pow]
  field_simp

namespace ValuativeRankOneBounds

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PolynomialReconstructionConditions.polynomial_data_of_core (h : σ.PolynomialReconstructionConditions ξ υ G N) : σ.MonicFamilyConditions ξ υ G N := by
  refine ⟨fun c => (h.exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq.monic, h.natDegree_eq, fun c => ?_, fun c => (h.exists_chart_for_parameter_fiber c).local_factor_congruence.1,
    fun c => (h.exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq, fun c => (h.exists_chart_for_parameter_fiber c).valuation_growth_of_transcendental, h.inherited_polynomial_eq, h.polynomial_data_eq⟩
  have := (h.exists_chart_for_parameter_fiber c).degree_condition_2
  rwa [h.natDegree_eq c] at this

omit [IsAlgClosed k] [Mie_100 k K] in
theorem MonicFamilyConditions.presentation_derivative_ne_zero (h : σ.MonicFamilyConditions ξ υ G N) :
    PlaneFunctionFieldPresentation ξ υ (G σ.subfield_degree_condition_holds_1) ∧ valuation_tuple_condition k ξ ∧ aevalAeval ξ υ (derivative (G σ.subfield_degree_condition_holds_1)) ≠ 0 := by
  have hp := h.energy_gap_le_perturbed_norm_sq σ.subfield_degree_condition_holds_1
  have hs := h.valuation_growth_of_transcendental σ.subfield_degree_condition_holds_1
  rw [h.inherited_polynomial_eq, h.polynomial_data_eq] at hp
  rw [h.inherited_polynomial_eq] at hs
  exact ⟨hp, hs, hp.derivative_ne_zero_iff.2 hs⟩

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem MonicFamilyConditions.aeval_denominator_ne_zero (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (N (σ.s c 0)) ≠ 0 := by
  intro e
  apply h.ne_zero c
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term, e, zero_div]

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem MonicFamilyConditions.coordinate_mul_eval_eq_eval (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    σ.chart_coordinate ξ υ G N c j / σ.chart_coordinate ξ υ G N c 0 * aevalAeval ξ υ (N (σ.s c 0)) =
      aevalAeval ξ υ (N (σ.s c j)) := by
  have h1 := h.presentation_derivative_ne_zero.2.2
  have h2 := h.aeval_denominator_ne_zero c
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term]
  field_simp

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem MonicFamilyConditions.affine_coordinate_relation_3 (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    σ.x_coord ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 1)) :=
  h.coordinate_mul_eval_eq_eval c 1

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem MonicFamilyConditions.affine_y_mul_denominator (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    σ.affine_y ξ υ G N c * aevalAeval ξ υ (N (σ.s c 0)) = aevalAeval ξ υ (N (σ.s c 2)) :=
  h.coordinate_mul_eval_eq_eval c 2

omit [IsAlgClosed k] [Mie_100 k K] in
private theorem MonicFamilyConditions.homogeneous_derivative_eval (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.bivariate_polynomial_1 G N c) = aevalAeval ξ υ (N (σ.s c 0)) ^ (σ.eight_times_genus_sub_one - 1) *
      aevalAeval (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (derivative (G c)) :=
  aeval_bivariate_reduction (h.affine_coordinate_relation_3 c) (h.affine_y_mul_denominator c) (h.degree_condition_2 c).derivative_coeff_bound

private theorem MonicFamilyConditions.chart_coordinate_derivative_identity (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    aevalAeval ξ υ (σ.bivariate_relation_1 G N c) = aevalAeval ξ υ (derivative (G σ.subfield_degree_condition_holds_1)) *
      aevalAeval ξ υ (N (σ.s c 0)) ^ 2 * rat_func_derivation k ξ (σ.x_coord ξ υ G N c) := by
  obtain ⟨hp, hξ, -⟩ := h.presentation_derivative_ne_zero
  have hD : ∀ u, aevalAeval ξ υ (scalar_extension_combine (G σ.subfield_degree_condition_holds_1) u) =
      aevalAeval ξ υ (derivative (G σ.subfield_degree_condition_holds_1)) * rat_func_derivation k ξ (aevalAeval ξ υ u) := fun u => by
    have := implicit_polynomial_derivative_identity (rat_func_derivation k ξ) hp.aeval_eq_zero u
    rwa [rat_func_derivation_self_1 hξ, mul_one] at this
  have ha := h.affine_coordinate_relation_3 c
  have hx := congrArg (rat_func_derivation k ξ) ha
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hx
  simp only [bivariate_relation_1, scalar_extension_ternary, map_sub, map_mul, hD]
  linear_combination (-(aevalAeval ξ υ (derivative (G σ.subfield_degree_condition_holds_1)) * aevalAeval ξ υ (N (σ.s c 0)))) * hx +
    (aevalAeval ξ υ (derivative (G σ.subfield_degree_condition_holds_1)) * rat_func_derivation k ξ (aevalAeval ξ υ (N (σ.s c 0)))) * ha

private theorem degree_eq_pred_add_one (σ : ValuativeRankOneBounds) : σ.eight_times_genus_sub_one = (σ.eight_times_genus_sub_one - 1) + 1 := by
  have := σ.two_le
  unfold eight_times_genus_sub_one
  omega

theorem MonicFamilyConditions.affine_chart_sections_iff_eval_eq (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) {w : ℕ} (u : k[X][Y]) {u' : k[X][Y]}
    (hu' : bivariate_total_degree_le_1 (w * σ.eight_times_genus_sub_one ^ 2) u') :
    σ.AffineChartSections G N c w u u' ↔ σ.bivariate_polynomial_value ξ υ G w u = σ.weighted_bivariate_value ξ υ G N c w u' := by
  obtain ⟨hp, -, hy0⟩ := h.presentation_derivative_ne_zero
  have hd := h.aeval_denominator_ne_zero c
  have hgy : aevalAeval (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) (derivative (G c)) ≠ 0 :=
    (h.energy_gap_le_perturbed_norm_sq c).derivative_ne_zero_iff.2 (h.valuation_growth_of_transcendental c)
  rw [AffineChartSections, ← hp.laurent_aeval_eq_zero_iff, map_sub, sub_eq_zero]
  simp only [map_mul, map_pow, h.homogeneous_derivative_eval c, h.chart_coordinate_derivative_identity c,
    aeval_bivariate_reduction (h.affine_coordinate_relation_3 c) (h.affine_y_mul_denominator c) hu', bivariate_polynomial_value, weighted_bivariate_value, bivariate_eval_term]
  obtain ⟨m, hm⟩ : ∃ m, σ.eight_times_genus_sub_one = m + 1 := ⟨_, σ.degree_eq_pred_add_one⟩
  rw [hm, Nat.add_sub_cancel, div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hy0) (pow_ne_zero _ hgy)]
  refine Iff.trans ?_ (mul_right_inj' (pow_ne_zero (w * ((m + 1) ^ 2 + 2)) hd))
  constructor <;> intro H <;> linear_combination H

theorem MonicFamilyConditions.chart_eval_eq_bivariate_value (h : σ.MonicFamilyConditions ξ υ G N) (w : ℕ) (u : k[X][Y]) :
    σ.weighted_bivariate_value ξ υ G N σ.subfield_degree_condition_holds_1 w u = σ.bivariate_polynomial_value ξ υ G w u := by
  rw [weighted_bivariate_value, h.inherited_polynomial_eq, h.polynomial_data_eq, rat_func_derivation_self_1 h.presentation_derivative_ne_zero.2.1, one_pow, mul_one]

theorem MonicFamilyConditions.affine_valuation_estimate (h : σ.MonicFamilyConditions ξ υ G N) {c : σ.Γ} {P : PadicComplexValuation k K}
    (hP : σ.valuation_class_condition ξ υ G N c P) (w : ℕ) (u : k[X][Y]) :
    P.1 (σ.weighted_bivariate_value ξ υ G N c w u) =
      P.1 (aevalAeval (σ.x_coord ξ υ G N c) (σ.affine_y ξ υ G N c) u) * WithZero.exp (((w : ℤ) • relative_derivation_at k ξ) P) := by
  obtain ⟨-, hξ, -⟩ := h.presentation_derivative_ne_zero
  have hxc := h.valuation_growth_of_transcendental c
  have hD : rat_func_derivation k ξ (σ.x_coord ξ υ G N c) ≠ 0 := (parameter_iff_derivation_ne_zero hξ).1 hxc
  have h0 : order_at_place k (σ.x_coord ξ υ G N c) P = 0 :=
    iterated_derivative_bound.order_at_place_eq_zero hP (h.monic c) (h.energy_gap_le_perturbed_norm_sq c).aeval_eq_zero (h.energy_gap_le_perturbed_norm_sq c).adjoin_eq_top_of_consecutive_orders
  have height_ratio_le := congrArg (fun D : Isr_100 k K => D P) (relative_derivation_change hξ hxc)
  simp only [Finsupp.add_apply, local_order_eq_valuation_exponent, valuation_expansion_eq hxc, h0] at height_ratio_le
  have wed_100 : P.1 (rat_func_derivation k ξ (σ.x_coord ξ υ G N c)) = WithZero.exp (relative_derivation_at k ξ P) := by
    rw [PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P hD]
    congr 1
    omega
  obtain ⟨-, hP2⟩ := id hP
  rw [weighted_bivariate_value, bivariate_eval_term, map_mul, map_div₀, map_pow, map_pow, hP2, one_pow, div_one, wed_100,
    Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem MonicFamilyConditions.bivariate_value_change_of_coordinates (h : σ.MonicFamilyConditions ξ υ G N)
    (hcov : ∀ P : PadicComplexValuation k K, σ.valuation_class_condition ξ υ G N (σ.base 0) P ∨ σ.valuation_class_condition ξ υ G N (σ.base 1) P) {w : ℕ}
    {u u' : k[X][Y]} (hu : σ.bivariate_polynomial_value ξ υ G w u = σ.weighted_bivariate_value ξ υ G N (σ.base 1) w u') :
    σ.bivariate_polynomial_value ξ υ G w u ∈ power_span_1 k ξ w := by
  rw [power_span_1, mem_divisor_space_iff]
  intro P
  have key : ∀ c, σ.valuation_class_condition ξ υ G N c P → ∀ v,
      P.1 (σ.weighted_bivariate_value ξ υ G N c w v) ≤ WithZero.exp (((w : ℤ) • relative_derivation_at k ξ) P) := by
    intro c hc v
    rw [h.affine_valuation_estimate hc]
    obtain ⟨hx1, -⟩ := id hc
    have hy1 := valuation_le_one_of_monic P (h.monic c) (h.energy_gap_le_perturbed_norm_sq c).aeval_eq_zero hx1
    exact mul_le_of_le_one_left' (bivariate_evaluation_valuation_le_one P hx1 hy1 v)
  rcases hcov P with hc | hc
  · rw [← h.chart_eval_eq_bivariate_value]
    exact key _ hc u
  · rw [hu]
    exact key _ hc u'

omit [IsAlgClosed k] [Mie_100 k K] in
theorem MonicFamilyConditions.chart_coordinate_eval_1 (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) :
    σ.bivariate_polynomial_value ξ υ G (4 * σ.eight_times_genus_sub_one) (N (σ.s c 0) * σ.bivariate_polynomial_1 G N c) =
      eval_bivariate_triple (σ.chart_coordinate ξ υ G N c) (G c) := by
  have hy0 := h.presentation_derivative_ne_zero.2.2
  rw [eval_bivariate_triple, h.natDegree_eq c, bivariate_polynomial_value, bivariate_eval_term, map_mul, h.homogeneous_derivative_eval c]
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term]
  obtain ⟨m, hm⟩ : ∃ m, σ.eight_times_genus_sub_one = m + 1 := ⟨_, σ.degree_eq_pred_add_one⟩
  rw [hm, Nat.add_sub_cancel, div_pow, ← pow_mul]
  ring

omit [IsAlgClosed k] [Mie_100 k K] in
theorem MonicFamilyConditions.chart_coordinate_evaluation (h : σ.MonicFamilyConditions ξ υ G N) (c : σ.Γ) (d : ℕ) (q : k[X][Y]) :
    σ.bivariate_polynomial_value ξ υ G (4 * d) (σ.polynomial_coordinate_value N c d q) =
      polynomial_map_of_coefficients d q (σ.chart_coordinate ξ υ G N c 0) (σ.chart_coordinate ξ υ G N c 1) (σ.chart_coordinate ξ υ G N c 2) := by
  have hy0 := h.presentation_derivative_ne_zero.2.2
  simp only [chart_coordinate, bivariate_polynomial_value, bivariate_eval_term, polynomial_coordinate_value, map_polynomial_of_coefficients_1]
  rw [homogeneous_eval_div_2 _ _ _ _ _ _ (pow_ne_zero _ hy0), ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [Mie_100 k K] in
theorem chart_coordinate_congr {N' : σ.FilteredRationalSection → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j)) :
    σ.chart_coordinate ξ υ G N' = σ.chart_coordinate ξ υ G N := by
  funext c j
  simp only [chart_coordinate, hN]

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PolynomialReconstructionConditions.congr (h : σ.PolynomialReconstructionConditions ξ υ G N) {N' : σ.FilteredRationalSection → k[X][Y]} (hN : ∀ c j, N' (σ.s c j) = N (σ.s c j))
    (hmem : ∀ s, σ.section_value ξ υ G N' s ∈ power_span_1 k ξ (σ.wt s)) : σ.PolynomialReconstructionConditions ξ υ G N' := by
  have e : σ.chart_coordinate ξ υ G N' = σ.chart_coordinate ξ υ G N := chart_coordinate_congr hN
  refine ⟨h.integral_basis_comparison, h.natDegree_eq, fun c => ?_, ?_, ?_, hmem, fun P => ?_, h.aeval_unramified_of_derivations_eq_zero⟩
  · rw [e]
    exact h.exists_chart_for_parameter_fiber c
  · simp only [x_coord, e]
    exact h.inherited_polynomial_eq
  · simp only [affine_y, e]
    exact h.polynomial_data_eq
  · simp only [valuation_class_condition, x_coord, affine_y, e]
    exact h.cover P

end ValuativeRankOneBounds

omit [IsAlgClosed k] [Mie_100 k K] in
theorem bivariate_eval_term_mul (x y : K) (G : k[X][Y]) (n w w' : ℕ) (u u' : k[X][Y]) :
    bivariate_eval_term x y G n (w + w') (u * u') = bivariate_eval_term x y G n w u * bivariate_eval_term x y G n w' u' := by
  rw [bivariate_eval_term, bivariate_eval_term, bivariate_eval_term, map_mul, add_mul, pow_add, mul_div_mul_comm]

omit [IsAlgClosed k] [Mie_100 k K] in
theorem bivariate_eval_term_pow (x y : K) (G : k[X][Y]) (n w m : ℕ) (u : k[X][Y]) :
    bivariate_eval_term x y G n (m * w) (u ^ m) = bivariate_eval_term x y G n w u ^ m := by
  rw [bivariate_eval_term, bivariate_eval_term, map_pow, div_pow, ← pow_mul]
  congr 2
  ring

omit [IsAlgClosed k] [Mie_100 k K] in
theorem bivariate_eval_sum_smul {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (t : α → k)
    (u : α → k[X][Y]) : bivariate_eval_term x y G n w (∑ a ∈ s, t a • u a) = ∑ a ∈ s, t a • bivariate_eval_term x y G n w (u a) := by
  simp only [bivariate_eval_term, map_sum, map_smul, Finset.sum_div, smul_div_assoc]

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PlaneFunctionFieldPresentation.bivariate_eval_eq_iff_dvd_sub {x y : K} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G) (hx : valuation_tuple_condition k x)
    (n w : ℕ) (u u' : k[X][Y]) : bivariate_eval_term x y G n w u = bivariate_eval_term x y G n w u' ↔ G ∣ u - u' := by
  have hy := h.derivative_ne_zero_iff.2 hx
  rw [bivariate_eval_term, bivariate_eval_term, div_left_inj' (pow_ne_zero _ hy), ← sub_eq_zero, ← map_sub, h.laurent_aeval_eq_zero_iff]

end w_arith.scalar_extension_condition_1
