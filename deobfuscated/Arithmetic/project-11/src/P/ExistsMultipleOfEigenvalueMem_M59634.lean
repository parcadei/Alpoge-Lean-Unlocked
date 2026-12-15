module

public import P.NormKroneckerEqMul_M44995
import P.PowMulMemOfSpanMulLe_M01774

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.galois_weight_type
variable {p : ℕ}

theorem galois_weight_estimate_2 (γ : galois_weight_type (p := p)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (A.indicator γ.1) ∧ BddAbove (A.indicator γ.1 '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := γ.2.2
  refine ⟨γ.2.1.indicator hA, C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self A γ.1 μ).trans (hC ⟨μ, hμ, rfl⟩)
def on (γ : galois_weight_type (p := p)) {A : Set ℝ} (hA : MeasurableSet A) : galois_weight_type (p := p) := ⟨_, galois_weight_estimate_2 γ hA⟩
theorem measurable_to_nnreal_and_bounded_image : Measurable Real.toNNReal ∧ BddAbove (Real.toNNReal '' Set.Ico 1 (p : ℝ)) := by
  refine ⟨measurable_real_toNNReal, p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_iff_le_coe.2 hμ.2.le
protected def analytic_at_matrix_of : galois_weight_type (p := p) := ⟨_, measurable_to_nnreal_and_bounded_image⟩
def exists_multiple_of_eigenvalue_mem (γ : galois_weight_type (p := p)) (n : ℤ) : Set ℝ := {μ | γ.1 μ = μ * (p : ℝ) ^ n}
theorem galois_weight_estimate_3 (γ : galois_weight_type (p := p)) (n : ℤ) : MeasurableSet (γ.exists_multiple_of_eigenvalue_mem n) :=
  measurableSet_eq_fun γ.2.1.coe_nnreal_real (measurable_id.mul_const _)

variable [Fact p.Prime] {t μ : ℝ}
theorem one_lt_exponent_1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
theorem integral_kernel_bounds (ht : 0 < t) (hμ : 0 < μ) : t ≤ integral_kernel_3 p t μ ∧ integral_kernel_3 p t μ < p * t := by
  rw [integral_kernel_3, ite_eq_right ht.ne']
  exact LogarithmicBounds.pow_mul_mem_of_span_mul_le one_lt_exponent_1 ht hμ
theorem integral_kernel_bounds_1 (ht : 0 ≤ t) (hμ : 0 < μ) : t ≤ integral_kernel_3 p t μ ∧ integral_kernel_3 p t μ ≤ p * t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [integral_kernel_3]
  · exact ⟨(integral_kernel_bounds ht hμ).1, (integral_kernel_bounds ht hμ).2.le⟩
theorem integral_kernel_eq_power (ht : 0 < t) (hμ : 0 < μ) {n : ℤ} (h : t ≤ μ * (p : ℝ) ^ n ∧ μ * (p : ℝ) ^ n < p * t) :
    integral_kernel_3 p t μ = μ * (p : ℝ) ^ n := by
  rw [integral_kernel_3, ite_eq_right ht.ne', LogarithmicBounds.plane_interpolation_bound one_lt_exponent_1 hμ (LogarithmicBounds.pow_mul_mem_of_span_mul_le one_lt_exponent_1 ht hμ) h]
theorem integral_kernel_idempotent (ht : 0 < t) (hμ : 0 < μ) : integral_kernel_3 p (integral_kernel_3 p t μ) μ = integral_kernel_3 p t μ := by
  have h := ht.trans_le (integral_kernel_bounds (p := p) ht hμ).1
  rw [integral_kernel_3, ite_eq_right ht.ne'] at h
  nth_rw 2 3 [integral_kernel_3]
  rw [ite_eq_right ht.ne']
  exact integral_kernel_eq_power h hμ ⟨le_rfl, lt_mul_of_one_lt_left h one_lt_exponent_1⟩
theorem integral_kernel_eq_or_mul_prime {t' : ℝ} (ht : 0 < t) (hμ : 0 < μ) (h : t < t') (h' : t' < p * t) :
    integral_kernel_3 p t' μ = integral_kernel_3 p t μ ∨ integral_kernel_3 p t' μ = p * integral_kernel_3 p t μ := by
  have hp := one_lt_exponent_1 (p := p)
  obtain ⟨h₁, h₂⟩ := integral_kernel_bounds (p := p) ht hμ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, integral_kernel_3 p t μ = μ * (p : ℝ) ^ n := ⟨_, ite_eq_right ht.ne'⟩
  rw [hn] at h₁ h₂ ⊢
  rcases le_or_gt t' (μ * (p : ℝ) ^ n) with h₃ | h₃
  · exact .inl (integral_kernel_eq_power (ht.trans h) hμ ⟨h₃, by nlinarith⟩)
  · have e : p * (μ * (p : ℝ) ^ n) = μ * (p : ℝ) ^ (n + 1) := by rw [zpow_add_one₀ (by linarith)]; ring
    exact .inr ((integral_kernel_eq_power (ht.trans h) hμ (by rw [← e]; constructor <;> nlinarith)).trans e.symm)

variable (γ : galois_weight_type (p := p)) (hμ : μ ∈ Set.Ico (1 : ℝ) p)
include hμ
theorem coe_kernel_bound : (γ.bounded_sum_nat_ceil.1 μ : ℝ) = integral_kernel_3 p (γ.1 μ) μ :=
  Real.coe_toNNReal _ ((γ.1 μ).2.trans (integral_kernel_bounds_1 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1)
theorem weight_le_ceil : γ.1 μ ≤ γ.bounded_sum_nat_ceil.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_kernel_bound hμ]
  exact (integral_kernel_bounds_1 (γ.1 μ).2 (one_pos.trans_le hμ.1)).1
theorem ceil_size_bounds : γ.bounded_sum_nat_ceil.1 μ ≤ p * γ.1 μ := by
  rw [← NNReal.coe_le_coe, γ.coe_kernel_bound hμ]
  exact (integral_kernel_bounds_1 (γ.1 μ).2 (one_pos.trans_le hμ.1)).2
theorem rounded_weight_eq_zero_or_zpow : γ.bounded_sum_nat_ceil.1 μ = 0 ∨ ∃ n : ℤ, γ.bounded_sum_nat_ceil.1 μ = μ * (p : ℝ) ^ n := by
  rw [← NNReal.coe_eq_zero, γ.coe_kernel_bound hμ, integral_kernel_3]
  split_ifs
  exacts [.inl rfl, .inr ⟨_, rfl⟩]
theorem scale_certificate_eq_max : (γ.root_enumeration_certificate_at_scale_1.1 μ : ℝ) = max (integral_kernel_3 p (γ.1 μ) μ - (p + 1) * γ.1 μ / 2) 0 := by
  rw [← γ.coe_kernel_bound hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (_ - ((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ)) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem galois_weight_kernel_coe : (γ.galois_weight_kernel.1 μ : ℝ) = max ((p + 1) * γ.1 μ / 2 - integral_kernel_3 p (γ.1 μ) μ) 0 := by
  rw [← γ.coe_kernel_bound hμ]
  refine NNReal.coe_sub_def.trans ?_
  change max (((((p : ℝ≥0) + 1) / 2 * γ.1 μ : ℝ≥0) : ℝ) - _) 0 = _
  push_cast
  rw [div_mul_eq_mul_div]
theorem scale_root_difference_eq_kernel_defect : (γ.galois_weight_kernel.1 μ - γ.root_enumeration_certificate_at_scale_1.1 μ : ℝ) = (p + 1) * γ.1 μ / 2 - integral_kernel_3 p (γ.1 μ) μ := by
  rw [γ.galois_weight_kernel_coe hμ, γ.scale_certificate_eq_max hμ, ← neg_sub ((p + 1) * (γ.1 μ : ℝ) / 2), max_zero_sub_max_neg_zero_eq_self]
omit hμ in
theorem weight_kernel_mul_root_eq_zero (μ : ℝ) : γ.galois_weight_kernel.1 μ * γ.root_enumeration_certificate_at_scale_1.1 μ = 0 := by
  rcases le_total ((γ.smul ((p + 1) / 2)).1 μ) (γ.bounded_sum_nat_ceil.1 μ) with h | h
  · exact mul_eq_zero_of_left (tsub_eq_zero_of_le h) _
  · exact mul_eq_zero_of_right _ (tsub_eq_zero_of_le h)
theorem kernel_sq_eq_rounding_error_sq : (γ.root_enumeration_certificate_at_scale_1.1 μ + γ.galois_weight_kernel.1 μ : ℝ) ^ 2 = ((p + 1) * γ.1 μ / 2 - integral_kernel_3 p (γ.1 μ) μ) ^ 2 := by
  have h : (γ.galois_weight_kernel.1 μ * γ.root_enumeration_certificate_at_scale_1.1 μ : ℝ) = 0 := by exact_mod_cast γ.weight_kernel_mul_root_eq_zero μ
  rw [← γ.scale_root_difference_eq_kernel_defect hμ]
  linarith
theorem commuting_nilpotent_derivation_reduction : ((p : ℝ≥0) + 1) * γ.1 μ + 2 * γ.root_enumeration_certificate_at_scale_1.1 μ = 2 * γ.bounded_sum_nat_ceil.1 μ + 2 * γ.galois_weight_kernel.1 μ := by
  have h := γ.scale_root_difference_eq_kernel_defect hμ
  rw [← γ.coe_kernel_bound hμ] at h
  apply NNReal.coe_injective
  push_cast
  linarith
omit hμ in
theorem twice_root_le_rounded_weight (μ : ℝ) : 2 * γ.root_enumeration_certificate_at_scale_1.1 μ ≤ ((p : ℝ≥0) + 2) * γ.bounded_sum_nat_ceil.1 μ :=
  mul_le_mul' le_add_self tsub_le_self
theorem twice_kernel_le_rounded_weight : 2 * γ.galois_weight_kernel.1 μ ≤ ((p : ℝ≥0) + 2) * γ.bounded_sum_nat_ceil.1 μ :=
  calc 2 * γ.galois_weight_kernel.1 μ ≤ 2 * (((p : ℝ≥0) + 1) / 2 * γ.1 μ) := mul_le_mul' le_rfl tsub_le_self
    _ = ((p : ℝ≥0) + 1) * γ.1 μ := by field_simp
    _ ≤ _ := mul_le_mul' (by gcongr; exact one_le_two) (γ.weight_le_ceil hμ)

end Ari_102.PrimeLocalAnalysis.galois_weight_type
