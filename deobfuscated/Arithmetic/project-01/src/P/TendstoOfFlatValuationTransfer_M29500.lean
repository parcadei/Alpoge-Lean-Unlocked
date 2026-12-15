import Mathlib
set_option autoImplicit false

noncomputable section
namespace SmoothHypersurfaces_1.centralizes_rational_vector.ContinuousMeasure_12
open MeasureTheory Set Real

def inv_product_pos_and_le_inv_mul_pow : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun r => .ofReal (exp (-r))
def cyclic_subspace_estimate : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc 0 (2 * π))
instance : SFinite inv_product_pos_and_le_inv_mul_pow := by unfold inv_product_pos_and_le_inv_mul_pow; infer_instance
instance : IsFiniteMeasure cyclic_subspace_estimate := Measure.smul_finite _ (by simp [pi_pos])

theorem exists_power_of_valuation_condition (k : ℕ) : Integrable (fun r => √r ^ k) inv_product_pos_and_le_inv_mul_pow := by
  rw [inv_product_pos_and_le_inv_mul_pow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  refine (GammaIntegral_convergent (s := k / 2 + 1) (by positivity)).congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (mem_Ioi.1 hr).le]
  congr 2
  ring

theorem integral_sqrt_pow_double_eq_factorial (a : ℕ) : ∫ r, √r ^ (a + a) ∂inv_product_pos_and_le_inv_mul_pow = a.factorial := by
  rw [inv_product_pos_and_le_inv_mul_pow, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp), ← Gamma_nat_eq_factorial, Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul, add_sub_cancel_right, rpow_natCast, pow_add, ← mul_pow, mul_self_sqrt (mem_Ioi.1 hr).le]

theorem integral_circle_character (m : ℤ) : ∫ θ : ℝ, Complex.exp (m * Complex.I * θ) ∂cyclic_subspace_estimate = if m = 0 then 1 else 0 := by
  rw [cyclic_subspace_estimate, integral_smul_measure, ← intervalIntegral.integral_of_le two_pi_pos.le]
  split_ifs with h
  · simp [h, pi_pos.le]
    field_simp
  · rw [integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.2 h) Complex.I_ne_zero), show (m * Complex.I * (2 * π : ℝ) : ℂ) = m * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem tendsto_of_flat_valuation_transfer : ∃ ν : Measure ℂ, IsFiniteMeasure ν ∧ ∀ a b : ℕ, Integrable (fun z => z ^ a * starRingEnd ℂ z ^ b) ν ∧
    ∫ z, z ^ a * starRingEnd ℂ z ^ b ∂ν = if a = b then (a.factorial : ℂ) else 0 := by
  let φ : ℝ × ℝ → ℂ := fun q => √q.1 * Complex.exp (Complex.I * q.2)
  have c : Continuous φ := by fun_prop
  have e : ∀ (a b : ℕ) q, φ q ^ a * starRingEnd ℂ (φ q) ^ b = ((√q.1 ^ (a + b) : ℝ) : ℂ) * Complex.exp ((a - b : ℤ) * Complex.I * q.2) := fun a b q => by
    simp only [φ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, mul_pow, ← Complex.exp_nat_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← pow_add]
    push_cast
    congr 2
    ring
  have m : ∀ a b : ℕ, AEStronglyMeasurable (fun z : ℂ => z ^ a * starRingEnd ℂ z ^ b) ((inv_product_pos_and_le_inv_mul_pow.prod cyclic_subspace_estimate).map φ) := fun a b =>
    ((continuous_pow a).mul (Complex.continuous_conj.pow b)).aestronglyMeasurable
  have i : ∀ a b : ℕ, Integrable (fun z => z ^ a * starRingEnd ℂ z ^ b) ((inv_product_pos_and_le_inv_mul_pow.prod cyclic_subspace_estimate).map φ) := fun a b => by
    rw [integrable_map_measure (m a b) c.aemeasurable]
    refine ((exists_power_of_valuation_condition (a + b)).ofReal.mul_prod (g := fun θ : ℝ => Complex.exp ((a - b : ℤ) * Complex.I * θ)) (.of_bound (by fun_prop) 1 (.of_forall fun θ => ?_))).congr
      (.of_forall fun q => (e a b q).symm)
    simp [Complex.norm_exp]
  refine ⟨_, (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℂ))).1 (by simpa using i 0 0), fun a b => ⟨i a b, ?_⟩⟩
  rw [integral_map c.aemeasurable (m a b)]
  simp only [e]
  rw [integral_prod_mul (fun r : ℝ => ((√r ^ (a + b) : ℝ) : ℂ)) fun θ : ℝ => Complex.exp ((a - b : ℤ) * Complex.I * θ), integral_circle_character, integral_complex_ofReal]
  by_cases h : a = b
  · simp [h, integral_sqrt_pow_double_eq_factorial]
  · simp [h, sub_eq_zero]

theorem all (n : ℕ) : ∃ μ : Measure (Fin n → ℂ), ∀ α β : Fin n → ℕ, Integrable (fun x => ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i)) μ ∧
    ∫ x, ∏ i, (x i ^ α i * starRingEnd ℂ (x i) ^ β i) ∂μ = if α = β then ∏ i, ((α i).factorial : ℂ) else 0 := by
  obtain ⟨ν, _, h⟩ := tendsto_of_flat_valuation_transfer
  refine ⟨Measure.pi fun _ => ν, fun α β => ⟨Integrable.fintype_prod (f := fun i z => z ^ α i * starRingEnd ℂ z ^ β i) fun i => (h _ _).1, ?_⟩⟩
  rw [integral_fintype_prod_eq_prod (f := fun i z => z ^ α i * starRingEnd ℂ z ^ β i)]
  simp only [(h _ _).2, Finset.prod_ite_zero, Finset.mem_univ, forall_const, funext_iff]
end SmoothHypersurfaces_1.centralizes_rational_vector.ContinuousMeasure_12
