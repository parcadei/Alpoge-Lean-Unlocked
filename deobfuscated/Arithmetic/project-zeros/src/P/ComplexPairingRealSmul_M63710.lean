module

public import P.WeightedNormMulLe_M04716
public import P.InducedFunctionCondition_M41277

@[expose] public section

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

noncomputable def complex_function_pairing (θ φ : G → ℂ) : ℂ :=
  ∑ σ : G, θ σ * ∑ τ : G, φ (σ * τ) * starRingEnd ℂ (φ τ)

theorem complex_pairing_real_smul (θ φ : G → ℂ) (c : ℝ) :
    complex_function_pairing θ (fun τ => (c : ℂ) * φ τ) = ((c ^ 2 : ℝ) : ℂ) * complex_function_pairing θ φ := by
  simp only [complex_function_pairing, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  push_cast
  ring

theorem complex_pairing_conj (θ φ : G → ℂ) :
    complex_function_pairing (fun σ => starRingEnd ℂ (θ σ)) (fun τ => starRingEnd ℂ (φ τ)) =
      starRingEnd ℂ (complex_function_pairing θ φ) := by
  simp only [complex_function_pairing, map_sum, map_mul, Complex.conj_conj]

theorem pairing_add_const (θ e : G → ℂ) (h0 : ∑ σ : G, θ σ = 0) (B : ℂ) :
    complex_function_pairing θ (fun τ => B + e τ) = complex_function_pairing θ e := by
  have key : ∀ σ : G, ∑ τ : G, (B + e (σ * τ)) * starRingEnd ℂ (B + e τ) =
      (∑ τ : G, (B * starRingEnd ℂ B + B * starRingEnd ℂ (e τ) + e τ * starRingEnd ℂ B)) +
        ∑ τ : G, e (σ * τ) * starRingEnd ℂ (e τ) := by
    intro σ
    have hs : ∑ τ : G, e (σ * τ) * starRingEnd ℂ B = ∑ τ : G, e τ * starRingEnd ℂ B :=
      Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun τ => rfl)
    simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hs]
    ring
  unfold complex_function_pairing
  simp_rw [key, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h0, zero_mul, zero_add]

theorem norm_pairing_perturbation_le (θ φ e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖φ τ‖ ≤ a)
    (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖complex_function_pairing θ (fun τ => φ τ + e τ) - complex_function_pairing θ φ‖ ≤
      (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  unfold complex_function_pairing
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [← mul_sub, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hτ : ∀ τ : G, ‖(φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
      φ (σ * τ) * starRingEnd ℂ (φ τ)‖ ≤ 2 * a * b + b ^ 2 := by
    intro τ
    have e1 : (φ (σ * τ) + e (σ * τ)) * starRingEnd ℂ (φ τ + e τ) -
        φ (σ * τ) * starRingEnd ℂ (φ τ) = φ (σ * τ) * starRingEnd ℂ (e τ) +
          e (σ * τ) * starRingEnd ℂ (φ τ) + e (σ * τ) * starRingEnd ℂ (e τ) := by
      rw [map_add]
      ring
    rw [e1]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    simp only [norm_mul, Complex.norm_conj]
    have h_loc_11541 : 0 ≤ a := (norm_nonneg _).trans (ha τ)
    have h_loc_885 : 0 ≤ b := (norm_nonneg _).trans (hb τ)
    have m1 := mul_le_mul (ha (σ * τ)) (hb τ) (norm_nonneg _) h_loc_11541
    have dot_product_singleton_words := mul_le_mul (hb (σ * τ)) (ha τ) (norm_nonneg _) h_loc_885
    have ad_cube_apply_eq_ad_apply := mul_le_mul (hb (σ * τ)) (hb τ) (norm_nonneg _) h_loc_885
    nlinarith
  calc _ ≤ ∑ τ : G, (2 * a * b + b ^ 2) := Finset.sum_le_sum fun τ _ => hτ τ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem exists_bounded_negative_pairing {θ : G → ℂ} (h : ¬ complex_character_condition θ) :
    ∃ φ : G → ℂ, (∀ τ, ‖φ τ‖ ≤ 1) ∧ (complex_function_pairing θ φ).re < 0 := by
  simp only [complex_character_condition, not_forall, not_le] at h
  obtain ⟨φ, hφ⟩ := h
  set c : ℝ := 1 + ∑ τ : G, ‖φ τ‖ with h_arg_3144
  have hc : 0 < c := by positivity
  refine ⟨fun τ => ((c⁻¹ : ℝ) : ℂ) * φ τ, fun τ => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hc),
      inv_mul_le_iff₀ hc]
    have : ‖φ τ‖ ≤ ∑ τ : G, ‖φ τ‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (φ i)) (Finset.mem_univ τ)
    linarith
  · rw [complex_pairing_real_smul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (by positivity) hφ

theorem complex_pairing_real_imag_bound {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ) (φ : G → ℂ) :
    (complex_function_pairing θ φ).re = (complex_function_pairing θ (fun τ => ((φ τ).re : ℂ))).re +
      (complex_function_pairing θ (fun τ => ((φ τ).im : ℂ))).re := by
  have has_fderiv_at_im_of_has_deriv_at : ∀ σ, (θ σ).im = 0 := fun σ => by
    have := congrArg Complex.im (hθ σ)
    simp only [Complex.conj_im] at this
    linarith
  simp only [complex_function_pairing, Complex.re_sum, Complex.mul_re, Complex.im_sum, has_fderiv_at_im_of_has_deriv_at, zero_mul, sub_zero,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib,
    ← mul_add]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  ring

theorem exists_bounded_negative_pairing_1 {θ : G → ℂ} (hθ : ∀ σ, starRingEnd ℂ (θ σ) = θ σ)
    (h : ¬ complex_character_condition θ) :
    ∃ x : G → ℝ, (∀ τ, |x τ| ≤ 1) ∧ (complex_function_pairing θ (fun τ => (x τ : ℂ))).re < 0 := by
  obtain ⟨φ, hφ1, hφ⟩ := exists_bounded_negative_pairing h
  rw [complex_pairing_real_imag_bound hθ] at hφ
  by_cases hx : (complex_function_pairing θ (fun τ => ((φ τ).re : ℂ))).re < 0
  · exact ⟨fun τ => (φ τ).re, fun τ => (Complex.abs_re_le_norm _).trans (hφ1 τ), hx⟩
  · refine ⟨fun τ => (φ τ).im, fun τ => (Complex.abs_im_le_norm _).trans (hφ1 τ), ?_⟩
    linarith

theorem transform_pairing_real_part (D : FiniteComplexExpansion sh) (T t : ℝ) (F : G → ℝ → ℝ) :
    ∑ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.conjugate_dual_list_criterion T k F F t).re =
      (complex_function_pairing (D.exists_aeval_compatible_specialization t) (fun τ => truncated_transform_integrand T (F τ) t)).re := by
  have h1 : ∀ k, (analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) * (D.conjugate_dual_list_criterion T k F F t).re =
      (((analyticOrderNatAt (D.fn k) (1 / 2 + t * I) : ℝ) : ℂ) * D.conjugate_dual_list_criterion T k F F t).re :=
    fun k => (Complex.re_ofReal_mul _ _).symm
  simp_rw [h1, ← Complex.re_sum]
  congr 1
  simp only [FiniteComplexExpansion.conjugate_dual_list_criterion, complex_function_pairing, FiniteComplexExpansion.exists_aeval_compatible_specialization, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2
