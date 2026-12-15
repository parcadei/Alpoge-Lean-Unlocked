import P.FinitePolynomialSystemEstimate_M23736
import P.MatrixBoundsOfEntrywiseApprox_M48802
import P.SeparatedBasisData_M52151
import P.ThetaValueEqPhaseMul_M08198
import P.NumberFieldExtensionBound_M00024

namespace w_arith.NatBounds.projective_height_bound
open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.RelativeForm_1 w_arith.V.EffectiveForm_1 w_arith.NatBounds.CommonModulusApproximation_1 w_arith.NatBounds.FiniteEnumeration_12 w_arith.NatBounds.ArithmeticEstimates
open NumberFieldEmbeddings_1 NumberFieldEmbeddings_1.RelativeForm_1 NumberField Module
open scoped Nat

open RingArithmetic in
theorem bound_index : RelativeForm_1.WittHomogeneityHypotheses := ⟨configuration_map_normalization, intermediate_field_integral_condition, valuation_measure_criterion_1, valuation_field_algebra_1, finite_valuation_data, exists_nonzero_valuation_between_bounds,
  arithmetic_lattice_condition_holds, intermediate_field_valuation_spec, valuation_number_field, valuation_dedekind, smooth_local_coordinates_exist, exists_scalar_transform_of_homogeneous, _, _, NaturalBounds.dedekind_uniform_bounds_ackermann⟩

private theorem log_abs_discr_nonneg_2 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem ackermann_uniform_degree_bound (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : period_log_height_discriminant_bound G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.exists_theta_coordinates_same_height M₀
  have h := (ackermann_factorial_bound G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.exi_130 L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := log_abs_discr_nonneg_2 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem prime_power_window_aux_bounds {H M₀ C : ℕ → ℕ} (h : Num_100 H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((degree_bound_of_growth_functions (fun G => (M₀ G)!) C g d + 7) * degree_bound_of_growth_functions (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : polynomial_level_bound (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold polynomial_level_bound
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101
      | apply h.pow_le_span_bounded_monomials
  have hc : degree_bound_of_growth_functions (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : uniform_dimension_bound (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold uniform_dimension_bound
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply growth_of_pointwise_le h hM
        | apply h.mat_101 | apply h.factorial_mul_exp_pow_le
    unfold degree_bound_of_growth_functions
    generalize uniform_dimension_bound _ _ = M at hL
    have hD : d * integral_degree_bound_7 (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold integral_degree_bound_7
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.mat_101 | apply h.pow_le_span_bounded_monomials
        | apply h.factorial_mul_exp_pow_le
    unfold geometric_degree_bound IdealMatrices.integral_degree_cutoff
    generalize d * integral_degree_bound_7 (8 * g) 1 M = D at hD
    generalize polynomial_level_bound (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply growth_of_pointwise_le h hC
      | apply h.lev_100 | apply h.mat_101 | apply h.pow_le_span_bounded_monomials | apply h.factorial_mul_exp_pow_le
  generalize degree_bound_of_growth_functions _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact parameter_expression_le_pow h (by decide) (by omega) | apply h.lev_100 | apply h.mat_101

theorem lang_silverman_bound_mono {K : Type} [Field K] [NumberField K] {A : AbelianHeights_1.AbelianVariety_1 K} {m H H'}
    (h : lang_silverman_height_bound_1 K A m H) (le : H ≤ H') : lang_silverman_height_bound_1 K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem ackermann_bound_of_arithmetic_scheme (mab_100 : matrix_bound_dedekind_number_field_condition) (cover : separated_basis_arithmetic_scheme_condition) : polynomial_expansion_bound fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H der_100
  refine lang_silverman_bound_mono (mab_100 _ (cover bound_index.finite_valuation_data _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) ackermann_uniform_degree_bound)
      K A S good m hm H der_100) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((ackermann_iterate_absorption (m := 24) (by omega) (prime_power_window_aux_bounds (M₀ := fun G => ack 9 (G + 5)) (prime_power_window_ack (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (norm_le_twice_error (m := 23) (by omega) t))
      (norm_le_twice_error (m := 23) (by omega)) _ _) (by omega)).trans (iterate_ack_le_succ 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (log_abs_discr_nonneg_2 K)

theorem triple_ackermann_bound (mab_100 : polynomial_expansion_bound fun g d => ack 26 (g + d + 5)) :
    affine_model_lang_silverman_height_condition fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine lang_silverman_bound_mono (mab_100 K A S good m hm _ (NaturalBounds.arithmetic_bound_condition_ackermann 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (log_abs_discr_nonneg_2 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end w_arith.NatBounds.projective_height_bound

namespace AbelianSetting_1
open NumberField Module AbelianVariety_1 w_arith.AbelianHeights_1.RelativeForm_1 w_arith.NatBounds.projective_height_bound

def number_field_ideal_bound_1 (c : ℕ → ℕ → ℕ) : Prop := field_family_relation_condition c fun {K _ A} P q C => A.relative_dimension_eq_one ≠ 0 → IsDense (hom_polynomial_submodule P) →
  1 ≤ C * q ∧ ∀ m, m.Regular_1 → lang_silverman_height_bound_1 K A.local_reduction_of_derivative_bound m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem logarithmic_bound_of_arithmetic_bound {c C : ℕ → ℕ → ℕ} (reduction_of_canonical_height_hypotheses : binary_growth_condition c) (h : affine_model_lang_silverman_height_condition C) :
    number_field_ideal_bound_1 fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := reduction_of_canonical_height_hypotheses K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.relative_dimension_eq_one (finrank ℚ K))
  refine ⟨?_, fun f hf => lang_silverman_bound_mono (h K A.local_reduction_of_derivative_bound S (fun w hw => (good w hw).local_reduction_of_derivative_bound) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.relative_dimension_eq_one _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.relative_dimension_eq_one (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end AbelianSetting_1
