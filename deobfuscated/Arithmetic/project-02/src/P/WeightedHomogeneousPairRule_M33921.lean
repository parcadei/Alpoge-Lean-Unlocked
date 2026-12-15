module
public import P.FiniteConditionOfCore_M20197

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [Mie_100 k K] {σ : ValuativeRankOneBounds} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.FilteredRationalSection → k[X][Y]}

private theorem regular_derivation_mul {A : Isr_100 k K} {s f : K} {P : PadicComplexValuation k K} (h : derivation_regular_at A s P) (hf : f ≠ 0) :
    derivation_regular_at (A - exists_monic_division_degree_bound k f) (s * f) P := by
  rw [derivation_regular_at, map_mul, h, P.valuation_eq_exp_neg_valuation_exponent hf, ← WithZero.exp_add, Finsupp.sub_apply, local_order_eq_valuation_exponent, sub_eq_add_neg]

theorem SmoothPlanePresentation.weighted_homogeneous_pair_rule {A : Isr_100 k K} {s : Fin 3 → K} {E : k[X][Y]} (h : SmoothPlanePresentation A s E) {f : K} (hf : f ≠ 0) :
    SmoothPlanePresentation (A - exists_monic_division_degree_bound k f) (fun j => s j * f) E ∧ triple_invariant (fun j => s j * f) = triple_invariant s ∧
      ternary_expression (fun j => s j * f) = ternary_expression s := by
  have hx : triple_invariant (fun j => s j * f) = triple_invariant s := mul_div_mul_right _ _ hf
  have hy : ternary_expression (fun j => s j * f) = ternary_expression s := mul_div_mul_right _ _ hf
  refine ⟨⟨⟨fun i => ?_, fun P => (h.free P).imp (regular_derivation_mul · hf) (regular_derivation_mul · hf), ?_, ?_⟩,
    ?_, h.degree_condition_2, ?_⟩, hx, hy⟩
  · rcases eq_or_ne (s i) 0 with e | e
    · simp [e]
    rw [mem_divisor_space_iff_1 (mul_ne_zero e hf), deriv_mul_eventually e hf]
    convert (mem_divisor_space_iff_1 e).1 (h.mem i) using 1
    abel
  · rw [hx]; exact h.transcendental
  · rw [hx, hy]; exact h.adjoin_eq_top_of_consecutive_orders
  · rw [hx, hy]; exact h.energy_gap_le_perturbed_norm_sq
  · rw [hx]; exact h.valuation_growth_of_transcendental

namespace ValuativeRankOneBounds

theorem ternary_expression_bound (hg : prime_matrix_condition_of_siegel_geometry k K = σ.g) {x₀ : K} (hx₀ : valuation_tuple_condition k x₀) {s : σ.Γ → Fin 3 → K}
    (hs : ∀ c, SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at k x₀) (s c) (G c)) (hξ : ξ = triple_invariant (s σ.subfield_degree_condition_holds_1))
    (h_mem_539 : υ = ternary_expression (s σ.subfield_degree_condition_holds_1)) {a : k} (ha : a ≠ 0)
    (hN : ∀ c j, σ.chart_coordinate ξ υ G N c j = a • (s c j * rat_func_derivation k ξ x₀ ^ 4))
    (hmem : ∀ t, σ.section_value ξ υ G N t ∈ power_span_1 k ξ (σ.wt t))
    (hcov : ∀ P : PadicComplexValuation k K, iterated_derivative_bound (triple_invariant (s (σ.base 0))) (ternary_expression (s (σ.base 0))) (G (σ.base 0)) P ∨
      iterated_derivative_bound (triple_invariant (s (σ.base 1))) (ternary_expression (s (σ.base 1))) (G (σ.base 1)) P)
    (h_loc_14836 : ∀ P : PadicComplexValuation k K, P.valuation_pow_degree_le_of_total_degree_le (s σ.subfield_degree_condition_holds_1 0) + (((4 : ℕ) : ℤ) • relative_derivation_at k x₀) P ≤ 1) :
    σ.PolynomialReconstructionConditions ξ υ G N ∧ (∀ c, σ.x_coord ξ υ G N c = triple_invariant (s c)) ∧ ∀ c, σ.affine_y ξ υ G N c = ternary_expression (s c) := by
  have hsep : valuation_tuple_condition k ξ := hξ ▸ (hs σ.subfield_degree_condition_holds_1).valuation_growth_of_transcendental
  have hD : rat_func_derivation k ξ x₀ ≠ 0 := (parameter_iff_derivation_ne_zero hsep).1 hx₀
  have ha' : algebraMap k K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  have hf : algebraMap k K a * rat_func_derivation k ξ x₀ ^ 4 ≠ 0 := mul_ne_zero ha' (pow_ne_zero _ hD)
  have h_loc_2874 : ∀ c, σ.chart_coordinate ξ υ G N c = fun j => s c j * (algebraMap k K a * rat_func_derivation k ξ x₀ ^ 4) :=
    fun c => funext fun j => by rw [hN, Algebra.smul_def]; ring
  have h_loc_17015 : ((4 : ℕ) : ℤ) • relative_derivation_at k x₀ - exists_monic_division_degree_bound k (algebraMap k K a * rat_func_derivation k ξ x₀ ^ 4) =
      ((4 : ℕ) : ℤ) • relative_derivation_at k ξ := by
    rw [deriv_mul_eventually ha' (pow_ne_zero _ hD), degree_eq_zero_iff_constant.2 ⟨a, rfl⟩, zero_add, ← zpow_natCast, divisor_pow_1,
      relative_derivation_change hsep hx₀, smul_add, add_sub_cancel_right]
  have hc : ∀ c, SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) (σ.chart_coordinate ξ υ G N c) (G c) ∧
      triple_invariant (σ.chart_coordinate ξ υ G N c) = triple_invariant (s c) ∧ ternary_expression (σ.chart_coordinate ξ υ G N c) = ternary_expression (s c) := by
    intro c
    rw [h_loc_2874 c, ← h_loc_17015]
    exact (hs c).weighted_homogeneous_pair_rule hf
  have hcx : ∀ c, σ.x_coord ξ υ G N c = triple_invariant (s c) := fun c => (hc c).2.1
  have h_mem_2362 : ∀ c, σ.affine_y ξ υ G N c = ternary_expression (s c) := fun c => (hc c).2.2
  have exists_weighted_homogeneous_monic_relation : ∀ c, (G c).natDegree = σ.eight_times_genus_sub_one := fun c => by
    have e := (hc c).1.nat_degree_eq
    rw [map_zsmul, (derivation_dimension_eq hsep).1, hg, smul_eq_mul] at e
    simp only [eight_times_genus_sub_one]
    push_cast at e
    omega
  have h_loc_23147 : ∀ P : PadicComplexValuation k K, -1 ≤ P.valuation_pow_degree_le_of_total_degree_le ξ := fun P => by
    have e := congrArg (· P) (hs σ.subfield_degree_condition_holds_1).negative_part_eq_add_four_smul
    simp only [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.add_apply,
      local_order_eq_valuation_exponent, ← hξ] at e
    have := h_loc_14836 P
    omega
  refine ⟨⟨hg, exists_weighted_homogeneous_monic_relation, fun c => (hc c).1, (hcx _).trans hξ.symm, (h_mem_2362 _).trans h_mem_539.symm, hmem, fun P => ?_, h_loc_23147⟩,
    hcx, h_mem_2362⟩
  simpa only [valuation_class_condition, hcx, h_mem_2362] using hcov P

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PolynomialReconstructionConditions.plane_presentation_specialize (h : σ.PolynomialReconstructionConditions ξ υ G N) : PlaneFunctionFieldPresentation ξ υ (G σ.subfield_degree_condition_holds_1) :=
  h.polynomial_data_of_core.presentation_derivative_ne_zero.1

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PolynomialReconstructionConditions.valuation_condition_of_reconstruction (h : σ.PolynomialReconstructionConditions ξ υ G N) : valuation_tuple_condition k ξ :=
  h.polynomial_data_of_core.presentation_derivative_ne_zero.2.1

theorem PolynomialReconstructionConditions.negative_part_eq_add_four_smul (h : σ.PolynomialReconstructionConditions ξ υ G N) (c : σ.Γ) :
    (exists_monic_division_degree_bound k (σ.x_coord ξ υ G N c))⁻ = exists_monic_division_degree_bound k (σ.chart_coordinate ξ υ G N c 0) + ((4 : ℕ) : ℤ) • relative_derivation_at k ξ :=
  (h.exists_chart_for_parameter_fiber c).toAnalyticGroupCoordinatesAtOne.negative_part_eq_add_four_smul

theorem PolynomialReconstructionConditions.specialized_polynomial_local_condition (h : σ.PolynomialReconstructionConditions ξ υ G N) (c : σ.Γ) (P : PadicComplexValuation k K) :
    σ.valuation_class_condition ξ υ G N c P ↔ derivation_regular_at (((4 * σ.eight_times_genus_sub_one : ℕ) : ℤ) • relative_derivation_at k ξ)
      (σ.bivariate_polynomial_value ξ υ G (4 * σ.eight_times_genus_sub_one) (N (σ.s c 0) * σ.bivariate_polynomial_1 G N c)) P := by
  have e : ((4 * σ.eight_times_genus_sub_one : ℕ) : ℤ) • relative_derivation_at k ξ = ((G c).natDegree : ℤ) • (((4 : ℕ) : ℤ) • relative_derivation_at k ξ) := by
    rw [h.natDegree_eq c, smul_smul]
    congr 1
    push_cast
    ring
  rw [h.polynomial_data_of_core.chart_coordinate_eval_1 c, e, (h.exists_chart_for_parameter_fiber c).triple_derivative_iff]

theorem Core.reconstruct_polynomial_values {x : σ.ChartCoefficientIndex → k} (h : Core x) (hA : σ.PolynomialReconstructionConditions ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x)) :
    PolynomialValueReconstruction x ξ υ :=
  { hA with value := h.auxiliary_transform_representation hA.polynomial_data_of_core }

omit [IsAlgClosed k] [Mie_100 k K] in
theorem PolynomialValueReconstruction.filtered_section_mul_derivative {x : σ.ChartCoefficientIndex → k} (h : PolynomialValueReconstruction x ξ υ) (c : σ.Γ) (t : σ.FilteredRationalSection) :
    σ.section_value ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) t *
        aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
          (derivative (exists_local_hypersurface_presentation x c)) ^ (σ.wt t * σ.eight_times_genus_sub_one) =
      aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
        (auxiliary_variable_polynomial_transform x c t) * rat_func_derivation k ξ (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) ^ σ.wt t := by
  have hG : aevalAeval (σ.x_coord ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c) (σ.affine_y ξ υ (exists_local_hypersurface_presentation x) (section_polynomial x) c)
      (derivative (exists_local_hypersurface_presentation x c)) ≠ 0 :=
    (h.exists_chart_for_parameter_fiber c).energy_gap_le_perturbed_norm_sq.derivative_ne_zero_iff.2 (h.exists_chart_for_parameter_fiber c).valuation_growth_of_transcendental
  rw [h.value c t, weighted_bivariate_value, bivariate_eval_term, div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero _ hG)]

end ValuativeRankOneBounds

end w_arith.scalar_extension_condition_1
