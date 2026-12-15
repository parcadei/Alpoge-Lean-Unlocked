module

public import P.ExistsUniformLocalFactorBound_M93813

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}

private noncomputable def complex_series_term (x : ℕ × ZMod p × ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ZMod.stdAddChar x.2.1 * qParam p z₁ ^ (x.1 + 1) * qParam p z₂ ^ (x.2.2 + 1)

private noncomputable def residue_series_term_1 (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (x : ℕ × ZMod p × ℕ)
    (z₁ z₂ : ℂ) : ℂ :=
  (residue_character_sum c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - complex_series_term x z₁ z₂)

private noncomputable def modular_series_term (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  ZMod.stdAddChar x.2 * qParam p z ^ (x.1 + 1)

private noncomputable def residue_series_term (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (x : ℕ × ZMod p) (z : ℂ) : ℂ :=
  (c ψ 0 (prime_residue_element (x.1 + 1 : ℕ) x.2 0) : ℂ) * Complex.log (1 - modular_series_term x z)

private noncomputable def residue_kernel_2 (c : prime_residue_space_2 p) (ψ : PairedCoordinateIndices p) (m₀ : ℕ) (z₁ z₂ : ℂ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p z₂ ^ d - ZMod.stdAddChar b * qParam p z₁ ^ a) ^ (residue_character_sum c ψ a b d).toNat

private theorem modular_pair_value_eq_tsum (τ₁ τ₂ : ℍ) :
    modular_pair_value c ψ τ₁ τ₂ = ∑' x, residue_series_term_1 c ψ x τ₁ τ₂ := rfl

private theorem residue_theta_value_zero (τ : ℍ) : residue_theta_value 0 c ψ τ = ∑' x, residue_series_term c ψ x τ := rfl

private theorem residue_character_sum_nonneg_1 (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) {a d : ℕ}
    (ha : 1 ≤ a) (hd : 1 ≤ d) (b : ZMod p) : 0 ≤ residue_character_sum c ψ a b d := by
  obtain ⟨-, -, -, hei_109, hcong, -, mem_adjoint_orbit_approximation_1, -⟩ := H.2.2 ψ hψ
  unfold residue_character_sum
  have hm : -((a : ℤ) * d) = -((a * d : ℕ) : ℤ) := by push_cast; ring
  rw [hm]
  by_cases hle : a * d ≤ m₀
  · by_cases hc : ((a * d : ℕ) : ZMod p) = (prime_residue_element (p := p) a b d).det
    · have h := (mem_adjoint_orbit_approximation_1 (a * d) (prime_residue_element a b d) (Nat.mul_pos ha hd) hle hc).1
      have hw : 0 ≤ wt t.1 t.2 ψ (prime_residue_element (p := p) (a : ℤ) b (d : ℤ)) (a * d : ℕ) := by
        unfold wt; positivity
      have h0 : (0 : ℝ) ≤ (c ψ (-((a * d : ℕ) : ℤ)) (prime_residue_element a b d) : ℝ) :=
        le_trans (by positivity) h
      exact_mod_cast h0
    · rw [hcong _ _ (by intro h; apply hc; push_cast at h ⊢; exact neg_injective h)]
  · rw [hei_109 _ _ (neg_lt_neg (by exact_mod_cast not_le.mp hle))]

private theorem residue_kernel_eq (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) (τ₁ τ₂ : ℍ) :
    residue_kernel_1 c ψ m₀ τ₁ τ₂ = residue_kernel_2 c ψ m₀ τ₁ τ₂ := by
  unfold residue_kernel_1 residue_kernel_2
  refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun d hd =>
    Finset.prod_congr rfl fun b _ => ?_
  rw [Finset.mem_Icc] at ha hd
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (residue_character_sum_nonneg_1 H hψ ha.1 hd.1 b)
  rw [hn, zpow_natCast, Int.toNat_natCast]

private theorem exists_fourier_coeff_growth_bound (H : modular_expansion_condition_1 t N₀ m₀ c F) :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ ψ : PairedCoordinateIndices p, ψ.GeneratedFunctionAlgebra t → ∀ (m : ℤ) (X : residue_ring_mod_nat p),
      |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)) := by
  obtain ⟨C, K, h⟩ := H.coefficient_exponential_bound
  refine ⟨max C 0, max K 0, le_max_right _ _, le_max_right _ _, fun ψ hψ m X =>
    (h ψ hψ m X).trans ?_⟩
  have hK : K * √(m : ℝ) ≤ max K 0 * √(m : ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr hK) (exp_pos _).le (le_max_right _ _)

private theorem sqrt_mul_le_weighted_sum {a d s₁ s₂ : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (h₁ : 0 ≤ s₁)
    (h₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) : √(a * d) ≤ s₁ * a + s₂ * d := by
  rw [Real.sqrt_le_left (by positivity)]
  have eventually_det_norm_controls_sum : 0 ≤ a * d := mul_nonneg ha hd
  nlinarith [sq_nonneg (s₁ * a - s₂ * d), mul_le_mul_of_nonneg_right hs eventually_det_norm_controls_sum]

private theorem exp_neg_pi_div_prime_lt_one {Y : ℝ} (hY : 0 < Y) : exp (-π * Y / p) < 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) Real.exp_zero
  have : 0 < π * Y / p := by positivity
  linarith [show -π * Y / p = -(π * Y / p) by ring]

private theorem norm_q_param_eq_and_le {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ‖qParam p z‖ ≤ exp (-π * Y / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_qParam]
  apply Real.exp_le_exp.mpr
  have h : π * Y / p ≤ 2 * π * z.im / p :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hp.le
  linarith [show -2 * π * z.im / p = -(2 * π * z.im / p) by ring,
    show -π * Y / p = -(π * Y / p) by ring]

private theorem norm_log_one_sub_le {y : ℂ} {r : ℝ} (hy : ‖y‖ ≤ r) (hr : r < 1) :
    ‖Complex.log (1 - y)‖ ≤ (1 - r)⁻¹ * ‖y‖ := by
  have hy1 : ‖-y‖ < 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_log_one_add_le hy1
  rw [norm_neg, ← sub_eq_add_neg] at h
  refine h.trans ?_
  have hu0 : 0 ≤ ‖y‖ := norm_nonneg _
  have hu1 : ‖y‖ < 1 := lt_of_le_of_lt hy hr
  have wed_100 : (1 - ‖y‖)⁻¹ ≤ (1 - r)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have height_cons_one_le_sum : 0 ≤ (1 - ‖y‖)⁻¹ := inv_nonneg.mpr (by linarith)
  have key : ‖y‖ * ((1 - ‖y‖) * (1 - ‖y‖)⁻¹) = ‖y‖ := by
    rw [mul_inv_cancel₀ (by linarith), mul_one]
  calc ‖y‖ ^ 2 * (1 - ‖y‖)⁻¹ / 2 + ‖y‖ ≤ (1 - ‖y‖)⁻¹ * ‖y‖ := by
        nlinarith [mul_nonneg (mul_nonneg hu0 hu0) height_cons_one_le_sum]
    _ ≤ (1 - r)⁻¹ * ‖y‖ := mul_le_mul_of_nonneg_right wed_100 hu0

private theorem summable_geometric_majorant {ρ₁ ρ₂ : ℝ} (h_loc_13208 : 0 ≤ ρ₁) (h₁ : ρ₁ < 1) (h_loc_17848 : 0 ≤ ρ₂)
    (h₂ : ρ₂ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p × ℕ => M * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  have g₁ : Summable fun i : ℕ => ρ₁ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_loc_13208 h₁)
  have g₂ : Summable fun j : ℕ => ρ₂ ^ (j + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h_loc_17848 h₂)
  have g₃ : Summable fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1) :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) (g := fun j : ℕ => ρ₂ ^ (j + 1))
      Summable.of_finite g₂ (fun _ => zero_le_one) (fun j => by positivity)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ₁ ^ (i + 1))
    (g := fun y : ZMod p × ℕ => (1 : ℝ) * ρ₂ ^ (y.2 + 1)) g₁ g₃ (fun i => by positivity)
    (fun y => by positivity)).mul_left _

private theorem summable_geometric_mul_zmod {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (M : ℝ) :
    Summable fun x : ℕ × ZMod p => M * (ρ ^ (x.1 + 1) * 1) := by
  have g₁ : Summable fun i : ℕ => ρ ^ (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one h0 h1)
  exact (Summable.mul_of_nonneg (f := fun i : ℕ => ρ ^ (i + 1)) (g := fun _ : ZMod p => (1 : ℝ))
    g₁ Summable.of_finite (fun i => by positivity) (fun _ => zero_le_one)).mul_left _

private theorem double_q_series_estimate {C K s₁ s₂ ρ₁ ρ₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : residue_ring_mod_nat p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs : 1 ≤ 4 * s₁ * s₂) {z₁ z₂ : ℂ}
    (h₁ : exp (K * s₁) * ‖qParam p z₁‖ ≤ ρ₁) (h₂ : exp (K * s₂) * ‖qParam p z₂‖ ≤ ρ₂)
    (h_le_7006 : ρ₁ ≤ 1) (h_ne_zero_1154 : ρ₂ ≤ 1) (hρ : ρ₁ * ρ₂ ≤ 1 / 2) (x : ℕ × ZMod p × ℕ) :
    ‖complex_series_term x z₁ z₂‖ ≤ 1 / 2 ∧
      ‖residue_series_term_1 c ψ x z₁ z₂‖ ≤ 3 / 2 * C * (ρ₁ ^ (x.1 + 1) * (1 * ρ₂ ^ (x.2.2 + 1))) := by
  obtain ⟨i, b, j⟩ := x
  have hq₁ : ‖qParam p z₁‖ ≤ ρ₁ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₁
  have hq₂ : ‖qParam p z₂‖ ≤ ρ₂ :=
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))).trans h₂
  have h_lt_351 : 0 ≤ ρ₁ := (norm_nonneg _).trans hq₁
  have h_le_8844 : 0 ≤ ρ₂ := (norm_nonneg _).trans hq₂
  have h_loc_9650 : ‖complex_series_term (i, b, j) z₁ z₂‖ = ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) := by
    simp [complex_series_term, ZMod.stdAddChar_apply]
  have h_loc_18716 : ‖complex_series_term (i, b, j) z₁ z₂‖ ≤ 1 / 2 := by
    rw [h_loc_9650]
    calc ‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1) ≤ ρ₁ ^ (i + 1) * ρ₂ ^ (j + 1) := by
          gcongr
      _ ≤ ρ₁ * ρ₂ := mul_le_mul (pow_le_of_le_one h_lt_351 h_le_7006 (by omega))
          (pow_le_of_le_one h_le_8844 h_ne_zero_1154 (by omega)) (by positivity) h_lt_351
      _ ≤ 1 / 2 := hρ
  refine ⟨h_loc_18716, ?_⟩
  have exh_100 : ‖Complex.log (1 - complex_series_term (i, b, j) z₁ z₂)‖ ≤
      3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1)) := by
    have h := Complex.norm_log_one_add_half_le_self (z := -complex_series_term (i, b, j) z₁ z₂)
      (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg, h_loc_9650] at h
  have hsq : √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ)) ≤
      s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ) := by
    have h := sqrt_mul_le_weighted_sum (a := ((i + 1 : ℕ) : ℝ)) (d := ((j + 1 : ℕ) : ℝ)) (by positivity)
      (by positivity) hs₁ hs₂ hs
    convert h using 2
    push_cast; ring
  have h_loc_16179 : ‖(residue_character_sum c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ ≤
      C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
    rw [Complex.norm_intCast]
    refine (hc _ _).trans ?_
    calc C * exp (K * √((((-(((i + 1 : ℕ) : ℤ) * -(((j + 1 : ℕ) : ℤ)))) : ℤ) : ℝ))) ≤
          C * exp (K * (s₁ * ((i + 1 : ℕ) : ℝ) + s₂ * ((j + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 2
          push_cast; ring
  calc ‖residue_series_term_1 c ψ (i, b, j) z₁ z₂‖ =
        ‖(residue_character_sum c ψ (i + 1 : ℕ) b (-((j + 1 : ℕ) : ℤ)) : ℂ)‖ *
          ‖Complex.log (1 - complex_series_term (i, b, j) z₁ z₂)‖ := norm_mul _ _
    _ ≤ C * (exp (K * s₁) ^ (i + 1) * exp (K * s₂) ^ (j + 1)) *
          (3 / 2 * (‖qParam p z₁‖ ^ (i + 1) * ‖qParam p z₂‖ ^ (j + 1))) :=
        mul_le_mul h_loc_16179 exh_100 (norm_nonneg _) (by positivity)
    _ = 3 / 2 * C * ((exp (K * s₁) * ‖qParam p z₁‖) ^ (i + 1) *
          (1 * (exp (K * s₂) * ‖qParam p z₂‖) ^ (j + 1))) := by ring
    _ ≤ 3 / 2 * C * (ρ₁ ^ (i + 1) * (1 * ρ₂ ^ (j + 1))) := by gcongr

private theorem exponential_series_bound {C K Y₁ Y₂ : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hc : ∀ (m : ℤ) (X : residue_ring_mod_nat p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ)))
    (h_loc_480 : 0 < Y₁) (h_loc_1239 : 0 < Y₂) (hY : (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) ≤ Y₁ * Y₂)
    {z₁ z₂ : ℂ} (h₁ : Y₁ < z₁.im) (h₂ : Y₂ < z₂.im) (x : ℕ × ZMod p × ℕ) :
    ‖complex_series_term x z₁ z₂‖ ≤ 1 / 2 ∧ ‖residue_series_term_1 c ψ x z₁ z₂‖ ≤
      3 / 2 * C * (exp (-π * Y₁ / p) ^ (x.1 + 1) * (1 * exp (-π * Y₂ / p) ^ (x.2.2 + 1))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < π / p := by positivity
  have hy₁ : 0 < z₁.im := h_loc_480.trans h₁
  have hy₂ : 0 < z₂.im := h_loc_1239.trans h₂
  set l : ℝ := π / (p * (K + 1)) with hl
  have h_le_477 : K * l ≤ π / p := by
    have e : K * l = K / (K + 1) * (π / p) := by rw [hl]; field_simp
    rw [e]
    exact mul_le_of_le_one_left ha.le (div_le_one_of_le₀ (by linarith) (by linarith))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ {Y y : ℝ}, 0 < y → Y < y →
      exp (K * (l * y)) * exp (-2 * π * y / p) ≤ exp (-π * Y / p) := by
    intro Y y hy h_loc_14519
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have e1 : -2 * π * y / p = -2 * (π / p) * y := by ring
    have e2 : -π * Y / p = -(π / p) * Y := by ring
    rw [e1, e2]
    nlinarith [mul_le_mul_of_nonneg_right h_le_477 hy.le, mul_lt_mul_of_pos_left h_loc_14519 ha]
  have hs : 1 ≤ 4 * (l * z₁.im) * (l * z₂.im) := by
    have h_loc_7969 : Y₁ * Y₂ < z₁.im * z₂.im := mul_lt_mul'' h₁ h₂ h_loc_480.le h_loc_1239.le
    have e : 4 * (l * z₁.im) * (l * z₂.im) =
        z₁.im * z₂.im / ((p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2)) := by
      rw [hl]; field_simp
    rw [e, le_div_iff₀ (by positivity), one_mul]
    linarith
  have hsum : p / π ≤ Y₁ + Y₂ := by
    have h1 : (p / π) ^ 2 / 4 ≤ Y₁ * Y₂ := by
      refine le_trans ?_ hY
      rw [show ((p : ℝ) / π) ^ 2 / 4 = p ^ 2 * 1 / (4 * π ^ 2) by ring]
      gcongr
      exact one_le_pow₀ (by linarith)
    have h2 : (p / π) ^ 2 ≤ (Y₁ + Y₂) ^ 2 := by nlinarith [sq_nonneg (Y₁ - Y₂)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hρ : exp (-π * Y₁ / p) * exp (-π * Y₂ / p) ≤ 1 / 2 := by
    rw [← Real.exp_add]
    refine le_trans (Real.exp_le_exp.mpr ?_) Real.exp_neg_one_lt_half.le
    have h3 : 1 ≤ π / p * (Y₁ + Y₂) := by
      calc (1 : ℝ) = π / p * (p / π) := by field_simp
        _ ≤ π / p * (Y₁ + Y₂) := by gcongr
    linarith [show -π * Y₁ / p + -π * Y₂ / p = -(π / p * (Y₁ + Y₂)) by ring]
  exact double_q_series_estimate hC hK hc (by positivity) (by positivity) hs
    (by rw [norm_qParam]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad hy₁ h₁) (by rw [norm_qParam]; exact parabolic_lie_automorphism_exp_of_nilpotent_ad hy₂ h₂)
    (exp_neg_pi_div_prime_lt_one h_loc_480).le (exp_neg_pi_div_prime_lt_one h_loc_1239).le hρ x

private theorem residue_series_term_bound {C K ρ : ℝ}
    (hc : ∀ (m : ℤ) (X : residue_ring_mod_nat p), |(c ψ m X : ℝ)| ≤ C * exp (K * √(m : ℝ))) {z : ℂ}
    (hq : ‖qParam p z‖ ≤ ρ) (hρ : ρ < 1) (x : ℕ × ZMod p) :
    ‖modular_series_term x z‖ ≤ ρ ∧ ‖residue_series_term c ψ x z‖ ≤ C * (1 - ρ)⁻¹ * (ρ ^ (x.1 + 1) * 1) := by
  obtain ⟨i, b⟩ := x
  have h_lt_505 : 0 ≤ ρ := (norm_nonneg _).trans hq
  have h_loc_9650 : ‖modular_series_term (i, b) z‖ = ‖qParam p z‖ ^ (i + 1) := by
    simp [modular_series_term, ZMod.stdAddChar_apply]
  have ten_101 : ‖qParam p z‖ ^ (i + 1) ≤ ρ ^ (i + 1) := by gcongr
  have h_loc_18716 : ‖modular_series_term (i, b) z‖ ≤ ρ := by
    rw [h_loc_9650]
    exact ten_101.trans (pow_le_of_le_one h_lt_505 hρ.le (by omega))
  refine ⟨h_loc_18716, ?_⟩
  have exh_100 := norm_log_one_sub_le h_loc_18716 hρ
  rw [h_loc_9650] at exh_100
  have h_loc_16179 : ‖(c ψ 0 (prime_residue_element (i + 1 : ℕ) b 0) : ℂ)‖ ≤ C := by
    rw [Complex.norm_intCast]
    simpa using hc 0 (prime_residue_element (i + 1 : ℕ) b 0)
  have analytic_geometry : 0 ≤ C := (norm_nonneg _).trans h_loc_16179
  have wed_100 : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc ‖residue_series_term c ψ (i, b) z‖ = ‖(c ψ 0 (prime_residue_element (i + 1 : ℕ) b 0) : ℂ)‖ *
        ‖Complex.log (1 - modular_series_term (i, b) z)‖ := norm_mul _ _
    _ ≤ C * ((1 - ρ)⁻¹ * ‖qParam p z‖ ^ (i + 1)) :=
        mul_le_mul h_loc_16179 exh_100 (norm_nonneg _) analytic_geometry
    _ ≤ C * ((1 - ρ)⁻¹ * ρ ^ (i + 1)) := by gcongr
    _ = C * (1 - ρ)⁻¹ * (ρ ^ (i + 1) * 1) := by ring

private theorem one_sub_mem_slit_plane {y : ℂ} (h : ‖y‖ < 1) : 1 - y ∈ Complex.slitPlane := by
  have h' := Complex.mem_slitPlane_of_norm_lt_one (z := -y) (by rwa [norm_neg])
  rwa [← sub_eq_add_neg] at h'

private theorem differentiable_at_residue_series_term (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖complex_series_term x z w‖ < 1) : DifferentiableAt ℂ (fun z => residue_series_term_1 c ψ x z w) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => complex_series_term x z w) z := by
    unfold complex_series_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_sub_mem_slit_plane h))

private theorem differentiable_at_residue_series_term_1 (x : ℕ × ZMod p × ℕ) {z w : ℂ}
    (h : ‖complex_series_term x w z‖ < 1) : DifferentiableAt ℂ (fun z => residue_series_term_1 c ψ x w z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => complex_series_term x w z) z := by
    unfold complex_series_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_sub_mem_slit_plane h))

private theorem differentiable_at_residue_theta_term (x : ℕ × ZMod p) {z : ℂ} (h : ‖modular_series_term x z‖ < 1) :
    DifferentiableAt ℂ (fun z => residue_series_term c ψ x z) z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have hd : DifferentiableAt ℂ (fun z => modular_series_term x z) z := by
    unfold modular_series_term; fun_prop
  exact (differentiableAt_const _).mul
    (((differentiableAt_const _).sub hd).clog (one_sub_mem_slit_plane h))

private theorem continuous_at_residue_series_term (x : ℕ × ZMod p × ℕ) {w : ℂ × ℂ}
    (h : ‖complex_series_term x w.1 w.2‖ < 1) :
    ContinuousAt (fun w : ℂ × ℂ => residue_series_term_1 c ψ x w.1 w.2) w := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have hd : ContinuousAt (fun w : ℂ × ℂ => complex_series_term x w.1 w.2) w := by
    unfold complex_series_term; fun_prop
  exact continuousAt_const.mul ((continuousAt_const.sub hd).clog (one_sub_mem_slit_plane h))

private theorem differentiable_residue_kernel_left (w : ℂ) :
    Differentiable ℂ fun z => residue_kernel_2 c ψ m₀ z w := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold residue_kernel_2; fun_prop

private theorem differentiable_residue_kernel_right (w : ℂ) :
    Differentiable ℂ fun z => residue_kernel_2 c ψ m₀ w z := by
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  unfold residue_kernel_2; fun_prop

private theorem continuous_residue_kernel : Continuous fun w : ℂ × ℂ => residue_kernel_2 c ψ m₀ w.1 w.2 := by
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  unfold residue_kernel_2; fun_prop

private theorem coe_of_complex_of_im_gt {Y : ℝ} (hY : 0 ≤ Y) {z : ℂ} (hz : Y < z.im) :
    ((ofComplex z : ℍ) : ℂ) = z := by
  rw [ofComplex_apply_of_im_pos (hY.trans_lt hz)]

theorem modular_expansion_condition_1.differentiable_on_modular_kernel (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => modular_kernel c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := exists_fourier_coeff_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_arg_1752
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have combine_arithmetic_bounds : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_loc_480 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_loc_22730 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    exponential_series_bound (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_loc_480 (half_pos hy) hY (combine_arithmetic_bounds z hz)
      (half_lt_self hy) x
  have hq : ∀ z ∈ U, ‖qParam p z‖ ≤ exp (-π * (2 * D / τ₂.im) / p) := fun z hz =>
    norm_q_param_eq_and_le h_loc_480.le (combine_arithmetic_bounds z hz)
  have hρ := exp_neg_pi_div_prime_lt_one (p := p) h_loc_480
  have hei_109 : DifferentiableOn ℂ (fun z => ∑' x, residue_series_term_1 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_majorant (by positivity) hρ (by positivity) (exp_neg_pi_div_prime_lt_one (half_pos hy))
        (3 / 2 * C))
      (fun x z hz => (differentiable_at_residue_series_term x
        (((h_loc_22730 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_loc_22730 x z hz).2)
  have hunit : DifferentiableOn ℂ (fun z => ∑' x, residue_series_term c ψ x z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_mul_zmod (by positivity) hρ (C * (1 - exp (-π * (2 * D / τ₂.im) / p))⁻¹))
      (fun x z hz => (differentiable_at_residue_theta_term x
        (((residue_series_term_bound (hc ψ hψ) (hq z hz) hρ x).1).trans_lt hρ)).differentiableWithinAt)
      hU (fun x z hz => (residue_series_term_bound (hc ψ hψ) (hq z hz) hρ x).2)
  have h_loc_3471 : DifferentiableOn ℂ (fun z => qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) *
      residue_kernel_2 c ψ m₀ z τ₂ * Complex.exp ((∑' x, residue_series_term_1 c ψ x z τ₂) + ∑' x, residue_series_term c ψ x z))
      U :=
    ((differentiableOn_const _).mul (differentiable_residue_kernel_left _).differentiableOn).mul
      (hei_109.add hunit).cexp
  refine h_loc_3471.congr fun z hz => ?_
  simp only [modular_kernel, residue_kernel_eq H hψ, modular_pair_value_eq_tsum, residue_theta_value_zero,
    coe_of_complex_of_im_gt h_loc_480.le (combine_arithmetic_bounds z hz)]

theorem modular_expansion_condition_1.differentiable_on_residue_kernel_left (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) : ∃ C : ℝ, ∀ τ₂ : ℍ,
      DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ (ofComplex z) τ₂) {z | C < z.im * τ₂.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := exists_fourier_coeff_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₂ => ?_⟩
  have hy := τ₂.im_pos
  set U : Set ℂ := {z | 2 * D < z.im * τ₂.im} with h_arg_1752
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_im.mul continuous_const)
  have combine_arithmetic_bounds : ∀ z ∈ U, 2 * D / τ₂.im < z.im := fun z hz => by
    rw [div_lt_iff₀ hy]; exact hz
  have h_loc_480 : 0 < 2 * D / τ₂.im := by positivity
  have hY : D ≤ 2 * D / τ₂.im * (τ₂.im / 2) := le_of_eq (by field_simp)
  have h_loc_22730 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    exponential_series_bound (z₂ := (τ₂ : ℂ)) hC hK (hc ψ hψ) h_loc_480 (half_pos hy) hY (combine_arithmetic_bounds z hz)
      (half_lt_self hy) x
  have hei_109 : DifferentiableOn ℂ (fun z => ∑' x, residue_series_term_1 c ψ x z τ₂) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_majorant (by positivity) (exp_neg_pi_div_prime_lt_one h_loc_480) (by positivity)
        (exp_neg_pi_div_prime_lt_one (half_pos hy)) (3 / 2 * C))
      (fun x z hz => (differentiable_at_residue_series_term x
        (((h_loc_22730 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_loc_22730 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_loc_3471 : DifferentiableOn ℂ (fun z => qParam p z ^ (-residue_component_value 0 c ψ m₀) *
      qParam p τ₂ ^ (-residue_component_value 1 c ψ m₀) * residue_kernel_2 c ψ m₀ z τ₂ *
        Complex.exp (∑' x, residue_series_term_1 c ψ x z τ₂)) U :=
    (((hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn.mul
      (differentiableOn_const _)).mul (differentiable_residue_kernel_left _).differentiableOn).mul
      hei_109.cexp
  refine h_loc_3471.congr fun z hz => ?_
  simp only [residue_kernel, residue_kernel_eq H hψ, modular_pair_value_eq_tsum, coe_of_complex_of_im_gt h_loc_480.le (combine_arithmetic_bounds z hz)]

theorem modular_expansion_condition_1.differentiable_on_residue_kernel_right (H : modular_expansion_condition_1 t N₀ m₀ c F)
    (hψ : ψ.GeneratedFunctionAlgebra t) : ∃ C : ℝ, ∀ τ₁ : ℍ,
      DifferentiableOn ℂ (fun z => residue_kernel c ψ m₀ τ₁ (ofComplex z)) {z | C < τ₁.im * z.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := exists_fourier_coeff_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD0 : 0 < D := by positivity
  refine ⟨2 * D, fun τ₁ => ?_⟩
  have hy := τ₁.im_pos
  set U : Set ℂ := {z | 2 * D < τ₁.im * z.im} with h_arg_1752
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)
  have combine_arithmetic_bounds : ∀ z ∈ U, 2 * D / τ₁.im < z.im := fun z hz => by
    have h : 2 * D < τ₁.im * z.im := hz
    rw [div_lt_iff₀ hy]; linarith [mul_comm τ₁.im z.im]
  have h_loc_1239 : 0 < 2 * D / τ₁.im := by positivity
  have hY : D ≤ τ₁.im / 2 * (2 * D / τ₁.im) := le_of_eq (by field_simp)
  have h_loc_22730 := fun (x : ℕ × ZMod p × ℕ) (z : ℂ) (hz : z ∈ U) =>
    exponential_series_bound (z₁ := (τ₁ : ℂ)) hC hK (hc ψ hψ) (half_pos hy) h_loc_1239 hY
      (half_lt_self hy) (combine_arithmetic_bounds z hz) x
  have hei_109 : DifferentiableOn ℂ (fun z => ∑' x, residue_series_term_1 c ψ x τ₁ z) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (summable_geometric_majorant (by positivity) (exp_neg_pi_div_prime_lt_one (half_pos hy)) (by positivity)
        (exp_neg_pi_div_prime_lt_one h_loc_1239) (3 / 2 * C))
      (fun x z hz => (differentiable_at_residue_series_term_1 x
        (((h_loc_22730 x z hz).1).trans_lt (by norm_num))).differentiableWithinAt)
      hU (fun x z hz => (h_loc_22730 x z hz).2)
  have hq : Differentiable ℂ (qParam (p : ℝ)) := differentiable_qParam
  have h_loc_3471 : DifferentiableOn ℂ (fun z => qParam p τ₁ ^ (-residue_component_value 0 c ψ m₀) *
      qParam p z ^ (-residue_component_value 1 c ψ m₀) * residue_kernel_2 c ψ m₀ τ₁ z *
        Complex.exp (∑' x, residue_series_term_1 c ψ x τ₁ z)) U :=
    (((differentiableOn_const _).mul
      (hq.zpow (Or.inl fun z => qParam_ne_zero z)).differentiableOn).mul
      (differentiable_residue_kernel_right _).differentiableOn).mul hei_109.cexp
  refine h_loc_3471.congr fun z hz => ?_
  simp only [residue_kernel, residue_kernel_eq H hψ, modular_pair_value_eq_tsum, coe_of_complex_of_im_gt h_loc_1239.le (combine_arithmetic_bounds z hz)]

theorem modular_expansion_condition_1.continuous_on_residue_kernel (H : modular_expansion_condition_1 t N₀ m₀ c F) (hψ : ψ.GeneratedFunctionAlgebra t) :
    ∃ C : ℝ, ContinuousOn (fun x : ℍ × ℍ => residue_kernel c ψ m₀ x.1 x.2)
      {x | C < x.1.im * x.2.im} := by
  obtain ⟨C, K, hC, hK, hc⟩ := exists_fourier_coeff_growth_bound H
  set D : ℝ := (p : ℝ) ^ 2 * (K + 1) ^ 2 / (4 * π ^ 2) with hD
  refine ⟨4 * D, fun x₀ hx₀ => ?_⟩
  have h1 := x₀.1.im_pos
  have h2 := x₀.2.im_pos
  have hx : 4 * D < x₀.1.im * x₀.2.im := hx₀
  have hY : D ≤ x₀.1.im / 2 * (x₀.2.im / 2) := by nlinarith
  set W : Set (ℂ × ℂ) := {w | x₀.1.im / 2 < w.1.im ∧ x₀.2.im / 2 < w.2.im} with hW
  have h_loc_22970 : IsOpen W :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_snd))
  have h_loc_22730 := fun (x : ℕ × ZMod p × ℕ) (w : ℂ × ℂ) (hw : w ∈ W) =>
    exponential_series_bound hC hK (hc ψ hψ) (half_pos h1) (half_pos h2) hY hw.1 hw.2 x
  have hei_109 : ContinuousOn (fun w : ℂ × ℂ => ∑' x, residue_series_term_1 c ψ x w.1 w.2) W :=
    continuousOn_tsum (fun x w hw => (continuous_at_residue_series_term x
        (((h_loc_22730 x w hw).1).trans_lt (by norm_num))).continuousWithinAt)
      (summable_geometric_majorant (by positivity) (exp_neg_pi_div_prime_lt_one (half_pos h1)) (by positivity)
        (exp_neg_pi_div_prime_lt_one (half_pos h2)) (3 / 2 * C))
      (fun x w hw => (h_loc_22730 x w hw).2)
  have hq : Continuous (qParam (p : ℝ)) := continuous_qParam
  have h_loc_3471 : ContinuousOn (fun w : ℂ × ℂ => qParam p w.1 ^ (-residue_component_value 0 c ψ m₀) *
      qParam p w.2 ^ (-residue_component_value 1 c ψ m₀) * residue_kernel_2 c ψ m₀ w.1 w.2 *
        Complex.exp (∑' x, residue_series_term_1 c ψ x w.1 w.2)) W :=
    ((((hq.comp continuous_fst).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn.mul
      ((hq.comp continuous_snd).zpow₀ _ fun w => Or.inl (qParam_ne_zero _)).continuousOn).mul
      continuous_residue_kernel.continuousOn).mul (Complex.continuous_exp.comp_continuousOn hei_109)
  have hcoe : Continuous fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)) :=
    (continuous_coe.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd)
  have hmem : ((x₀.1 : ℂ), (x₀.2 : ℂ)) ∈ W := ⟨half_lt_self h1, half_lt_self h2⟩
  have hat := ContinuousAt.comp (f := fun x : ℍ × ℍ => ((x.1 : ℂ), (x.2 : ℂ)))
    (h_loc_3471.continuousAt (h_loc_22970.mem_nhds hmem)) hcoe.continuousAt
  refine (hat.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  simp only [Function.comp_apply, residue_kernel, residue_kernel_eq H hψ, modular_pair_value_eq_tsum]

end PrimeValuations.E
