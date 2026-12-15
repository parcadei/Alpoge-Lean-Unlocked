import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma exists_common_nonzero_point_1 (hs : extend_family_off_zero_locus) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g)
    (eq_zero_of_rat_mul_integral : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, local_valuation_transfer_of_variable_family, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, h_loc_21031⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((h_loc_21031 ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((local_valuation_transfer_of_variable_family hc f hf eq_zero_of_rat_mul_integral).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := h_loc_21031 ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma differentiable_point_germ_mul_1 {U : BoundaryClosedFlags X n} {f g : X → ℂ} (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma differentiable_germ_pow_1 {U : BoundaryClosedFlags X n} {f : X → ℂ} (hf : U.DifferentiablePointGerm f) (m : ℕ) : U.DifferentiablePointGerm (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem valuation_differential_log_estimate : summation_condition := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have tan_101 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨h_arg_13952, h_loc_23154, C₁, hC₁⟩, phi_apply_ne_zero⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨h_arg_724, h_arg_4393, C₂, hC₂⟩, psi_apply_ne_zero⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨h_arg_11928, h_arg_8217, C₃, h_loc_13037⟩, h_arg_12327⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.DifferentiablePointGerm f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff eva_108
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact eva_108 (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have h_loc_15711 := hnz h_arg_13952 h_loc_23154 phi_apply_ne_zero
  have h_loc_23095 := hnz h_arg_724 h_arg_4393 psi_apply_ne_zero
  have h_loc_3223 := hnz h_arg_11928 h_arg_8217 h_arg_12327
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := exists_common_nonzero_point_1 G.exists_bihomogeneous_coordinates.analytic_family_specialization_1 hU.1 hc h_arg_13952 h_arg_724 h_loc_15711 h_loc_23095
  obtain ⟨x, hx, h_arg_6600, h₃x⟩ := exists_common_nonzero_point_1 G.exists_bihomogeneous_coordinates.analytic_family_specialization_1 hU.1 hc
    (differentiable_point_germ_mul_1 (differentiable_germ_pow_1 h_arg_13952 p₁) (differentiable_germ_pow_1 h_arg_724 p₂)) h_arg_11928
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ h_loc_3223
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨differentiable_point_germ_mul_1 (differentiable_point_germ_mul_1 (differentiable_germ_pow_1 h_arg_13952 p₁) (differentiable_germ_pow_1 h_arg_724 p₂)) (differentiable_germ_pow_1 h_arg_11928 p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [h_arg_8217 y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold BoundaryClosedFlags.α Hyperbolic_1.exists_bounded_radical_certificate
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have h_loc_8880 : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (h_loc_13037 y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have parabolic_lie_automorphism_exp_of_nilpotent_ad := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    have hM := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this h_arg_6600
    exact mul_ne_zero h_arg_6600 (pow_ne_zero _ h₃x) this

end w_arith.PolynomialLinearAlgebra_1.Cone
