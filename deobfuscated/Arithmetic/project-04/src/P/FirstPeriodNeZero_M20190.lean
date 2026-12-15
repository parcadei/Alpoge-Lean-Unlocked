module
public import P.AnalyticTruncationOrder_M64584

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily

open AbcStatement_1

namespace directional_derivative_bound

private theorem first_period_ne_zero_2 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

private theorem second_period_ne_zero_5 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private theorem half_period_shift_eq_coordinates (Λ : PeriodPair) (p : ℕ) [NeZero p] (a ζ : ℂ) :
    (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, a] : Fin 2 → ℂ) =
      period_coordinate_pair Λ p (p * ζ / Λ.ω₁) (p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁) := by
  have h₁ := first_period_ne_zero_2 Λ
  have h₂ := second_period_ne_zero_5 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  funext i
  fin_cases i <;> simp [period_coordinate_pair] <;> field_simp

private theorem exists_simultaneous_period_approximation (Λ : PeriodPair) (p a : ℕ) (r : ℝ) (ζ : ℂ) (h_loc_10644 : WeightedLatticeBasis Λ)
    (h : p * (a + 1) * ‖ζ‖ ≤ r * ‖Λ.ω₁‖) :
    ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
      ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
  have h₁ : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (first_period_ne_zero_2 Λ)
  have h₂ : ‖Λ.ω₁‖ ≤ ‖Λ.ω₂‖ := h_loc_10644.1
  have hz := norm_nonneg ζ
  have hA : ‖(p : ℂ) * ζ / Λ.ω₁‖ = p * ‖ζ‖ / ‖Λ.ω₁‖ := by simp
  have hB : ‖(p : ℂ) * a * ζ / Λ.ω₂‖ = p * a * ‖ζ‖ / ‖Λ.ω₂‖ := by simp
  have hB' : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₂‖ ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ :=
    div_le_div_of_nonneg_left (by positivity) h₁ h₂
  have hsum : (p : ℝ) * a * ‖ζ‖ / ‖Λ.ω₁‖ + p * ‖ζ‖ / ‖Λ.ω₁‖ ≤ r := by
    rw [← add_div, div_le_iff₀ h₁]; nlinarith
  have hpa : (0 : ℝ) ≤ p * a * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  have hp1 : (0 : ℝ) ≤ p * ‖ζ‖ / ‖Λ.ω₁‖ := by positivity
  refine ⟨by rw [hA]; linarith, by rw [hB]; linarith, ?_⟩
  calc _ ≤ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ + ‖(p : ℂ) * ζ / Λ.ω₁‖ := norm_sub_le _ _
    _ ≤ r := by rw [hA, hB]; linarith

end directional_derivative_bound

open directional_derivative_bound in
theorem directional_derivative_bound_2 : directional_derivative_bound := by
  intro hAn h_loc_4955 h_mem_1968 p _ Λ c S S' Φ a k n r R E σ hp h_loc_10644 hn hR hσ hrn h_loc_20398 h_loc_18163 hS hΦ local_valuation_transfer_of_variable_family
  set F : ℂ → ℂ := fun ζ => period_matrix_sum Λ c (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)])
    with hF
  have h_loc_18716 : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R,
      ‖(p : ℂ) * ζ / Λ.ω₁‖ ≤ r ∧ ‖(p : ℂ) * a * ζ / Λ.ω₂‖ ≤ r ∧
        ‖(p : ℂ) * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁‖ ≤ r := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    refine exists_simultaneous_period_approximation Λ p a r ζ h_loc_10644 (le_trans ?_ h_loc_18163)
    gcongr
  have hdiff : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    intro ζ hζ
    obtain ⟨ht, hu, -⟩ := h_loc_18716 ζ hζ
    have h_loc_23654 : ∀ (i : Fin 2) (b : Fin 2 → ZMod p),
        (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ) i + scaled_period_vector Λ b ∉
          Λ.lattice := by
      intro i b
      rw [half_period_shift_eq_coordinates Λ p]
      fin_cases i
      · simpa [period_coordinate_pair] using h_loc_4955 p Λ 0 _ b hp h_loc_10644 (ht.trans h_loc_20398)
      · simpa [period_coordinate_pair] using h_loc_4955 p Λ 1 _ b hp h_loc_10644 (hu.trans h_loc_20398)
    have hg : DifferentiableAt ℂ
        (fun ζ : ℂ => (![Λ.ω₁ / 2, Λ.ω₂ / 2] + ζ • ![1, ((a : ℕ) : ℂ)] : Fin 2 → ℂ)) ζ :=
      (differentiableAt_const _).add (differentiableAt_id.smul_const _)
    exact ((hAn p Λ c _ h_loc_23654).differentiableAt.comp ζ hg).differentiableWithinAt
  have hbound : ∀ ζ ∈ Metric.closedBall (0 : ℂ) R, ‖F ζ‖ ≤ E / σ ^ 2 := by
    intro ζ hζ
    obtain ⟨ht, hu, hs⟩ := h_loc_18716 ζ hζ
    set t : ℂ := p * ζ / Λ.ω₁
    set s : ℂ := p * a * ζ / Λ.ω₂ - p * ζ / Λ.ω₁
    have polynomial_criterion_of_level_bounds : t + s = p * a * ζ / Λ.ω₂ := by ring
    have trace_bound_of_entry_bounds : ‖t‖ ≤ r := ht
    have h_le_1234 : ‖t + s‖ ≤ r := by rw [polynomial_criterion_of_level_bounds]; exact hu
    have has_fderiv_at_im_of_has_deriv_at : |t.im| ≤ 1 / n := (Complex.abs_im_le_norm t).trans (trace_bound_of_entry_bounds.trans hrn)
    have com_102 : Φ t s = S t * S' (t + s) * F ζ := by
      rw [local_valuation_transfer_of_variable_family t s (trace_bound_of_entry_bounds.trans h_loc_20398) (h_le_1234.trans h_loc_20398), hF]
      simp only
      rw [half_period_shift_eq_coordinates Λ p]
    have hE := hΦ t s has_fderiv_at_im_of_has_deriv_at hs
    obtain ⟨hS₁, -⟩ := hS t trace_bound_of_entry_bounds
    obtain ⟨-, hS₂⟩ := hS (t + s) h_le_1234
    rw [com_102, norm_mul, norm_mul] at hE
    rw [le_div_iff₀ (by positivity)]
    have hF0 := norm_nonneg (F ζ)
    calc ‖F ζ‖ * σ ^ 2 = σ * σ * ‖F ζ‖ := by ring
      _ ≤ ‖S t‖ * ‖S' (t + s)‖ * ‖F ζ‖ := by gcongr
      _ ≤ E := hE
  have hC := h_mem_1968 F R (E / σ ^ 2) k hR hdiff hbound
  show ‖iteratedDeriv k F 0‖ ≤ _
  calc _ ≤ _ := hC
    _ = k.factorial * E / (σ ^ 2 * R ^ k) := by ring

end Corollaries_1.zilber_pink_conjecture_1.ContinuousFamily
