module

public import P.ComplexPairingRealSmul_M63710
public import P.EvenEmbeddingCounterexampleBound_M87396
public import P.FrequencyKernelShiftFormula_M12531

@[expose] public section

namespace ExtendedRiemannHypothesis_1.AnalyticMeasure_2

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem norm_complex_pairing_le (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖complex_function_pairing θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := norm_pairing_perturbation_le θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : complex_function_pairing θ 0 = 0 := by simp [complex_function_pairing]
  simpa [hz] using h

theorem real_pairing_perturbation_le (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (complex_function_pairing θ (fun τ => A τ + e τ)).re ≤
      (complex_function_pairing θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := norm_pairing_perturbation_le θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (complex_function_pairing θ (fun τ => A τ + e τ) - complex_function_pairing θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem three_frequency_pairing_sum_bound (D : FiniteComplexExpansion sh) (h0 : ∑ σ : G, D.exists_aeval_compatible_specialization 0 σ = 0) {γ : ℝ}
    (hγ : ¬ complex_character_condition (D.exists_aeval_compatible_specialization γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (complex_function_pairing (D.exists_aeval_compatible_specialization t) (fun τ => truncated_transform_integrand T (target γ ψ u0 T τ) t)).re ≤
        -(κ * integral_cutoff u0 T ^ 2) + C * (integral_cutoff u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | h_ne_zero_669
  · have hθ : ∀ σ, starRingEnd ℂ (D.exists_aeval_compatible_specialization 0 σ) = D.exists_aeval_compatible_specialization 0 σ := fun σ => by
      have := even_embedding_counterexample_bound D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := exists_bounded_negative_pairing_1 hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(complex_function_pairing (D.exists_aeval_compatible_specialization 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => truncated_transform_integrand T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (integral_cutoff u0 T : ℂ) + ((integral_cutoff u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [frequency_kernel_shift_formula _ _ hu0 hT]
      simp only [add_zero, sub_zero, frequency_kernel_zero hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, pairing_add_const _ _ h0, complex_pairing_real_smul, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := exists_bounded_negative_pairing hγ
    have hg : 0 < |γ| := abs_pos.2 h_ne_zero_669
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.exists_aeval_compatible_specialization 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.exists_aeval_compatible_specialization γ σ‖ with hS1
    set paired_coordinate_locus_1 : ℝ := ∑ σ : G, ‖D.exists_aeval_compatible_specialization (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set exi_122 : ℝ := 2 / |γ| with analytic_polynomial_condition_of_special_linear
    have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
    have h_le_8644 : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_le_5725 : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_loc_6700 : 0 ≤ paired_coordinate_locus_1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have h_le_2597 : 0 ≤ b := by positivity
    have h_ne_zero_658 : 0 ≤ exi_122 := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(complex_function_pairing (D.exists_aeval_compatible_specialization γ) φ).re / 2, by linarith, S0 * (n * exi_122 ^ 2) + (S1 + paired_coordinate_locus_1) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := integral_cutoff u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_frequency_kernel_le_1 hu0 hT 0)
    have h_loc_13085 : ∀ ξ : ℝ, ξ ≠ 0 → ‖frequency_kernel u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      norm_frequency_kernel_le hu0 hT hξ
    have h_loc_2946 : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * frequency_kernel u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * frequency_kernel u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := h_loc_13085 ξ hξ
      have h2 := hφ1 τ
      have h_loc_11991 : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖frequency_kernel u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖frequency_kernel u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have h_loc_24334 : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have h_loc_228 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have h_loc_18716 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => h_ne_zero_669 h.symm, fun h => h_ne_zero_669 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact h_ne_zero_669 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (complex_function_pairing (D.exists_aeval_compatible_specialization 0) (fun τ => truncated_transform_integrand T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * exi_122 ^ 2) := by
      have hF : (fun τ => truncated_transform_integrand T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * frequency_kernel u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * frequency_kernel u0 T (-γ)) := by
        funext τ
        rw [frequency_kernel_shift_formula _ _ hu0 hT, frequency_kernel_zero hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, pairing_add_const _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (norm_complex_pairing_le _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (h_loc_2946 τ γ h_ne_zero_669).1
      have h2 := (h_loc_2946 τ (-γ) (neg_ne_zero.2 h_ne_zero_669)).2
      rw [abs_neg] at h2
      rw [analytic_polynomial_condition_of_special_linear]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (complex_function_pairing (D.exists_aeval_compatible_specialization γ) (fun τ => truncated_transform_integrand T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (complex_function_pairing (D.exists_aeval_compatible_specialization γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => truncated_transform_integrand T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (frequency_kernel u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * frequency_kernel u0 T (γ + γ)) := by
        funext τ
        rw [frequency_kernel_shift_formula _ _ hu0 hT, sub_self, frequency_kernel_zero hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (real_pairing_perturbation_le _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_loc_13085 γ h_ne_zero_669
        have h2 := (h_loc_2946 τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero h_ne_zero_669)).1
        rw [h_loc_24334] at h2
        linarith
      · rw [complex_pairing_real_smul, Complex.re_ofReal_mul]
    have e2 : (complex_function_pairing (D.exists_aeval_compatible_specialization (-γ)) (fun τ => truncated_transform_integrand T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (complex_function_pairing (D.exists_aeval_compatible_specialization γ) φ).re + paired_coordinate_locus_1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => truncated_transform_integrand T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (frequency_kernel u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * frequency_kernel u0 T (-γ - γ)) := by
        funext τ
        rw [frequency_kernel_shift_formula _ _ hu0 hT, neg_add_cancel, frequency_kernel_zero hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (real_pairing_perturbation_le _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := h_loc_13085 (-γ) (neg_ne_zero.2 h_ne_zero_669)
        rw [abs_neg] at h1
        have h2 := (h_loc_2946 τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero h_ne_zero_669))).2
        rw [Complex.conj_conj] at *
        rw [h_loc_228] at h2
        linarith
      · have hθ : D.exists_aeval_compatible_specialization (-γ) = fun σ => starRingEnd ℂ (D.exists_aeval_compatible_specialization γ σ) := funext (even_embedding_counterexample_bound D γ)
        have hc : (complex_function_pairing (D.exists_aeval_compatible_specialization (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (complex_function_pairing (D.exists_aeval_compatible_specialization γ) φ).re := by
          rw [hθ, complex_pairing_conj, Complex.conj_re]
        rw [complex_pairing_real_smul, Complex.re_ofReal_mul, hc]
    have h_loc_7283 : 0 ≤ B * b := mul_nonneg hB0 h_le_2597
    have t1 : 0 ≤ S0 * (n * exi_122 ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + paired_coordinate_locus_1) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end ExtendedRiemannHypothesis_1.AnalyticMeasure_2
