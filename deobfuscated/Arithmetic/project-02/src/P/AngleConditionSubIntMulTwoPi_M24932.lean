import Mathlib

open Complex Filter Topology Set

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ComplexReal

def complex_parameter_condition (u : ℂ) : Prop := 0 < u.re ∨ (u.re = 0 ∧ 0 < u.im)

private def angle_condition (ψ : ℝ) : Prop := 0 < Real.cos ψ ∨ (Real.cos ψ = 0 ∧ 0 < Real.sin ψ)

theorem half_plane_neg_iff {u : ℂ} (hu : u ≠ 0) : complex_parameter_condition (-u) ↔ ¬complex_parameter_condition u := by
  unfold complex_parameter_condition
  simp only [neg_re, neg_im, neg_pos, neg_eq_zero]
  constructor
  · rintro (h | ⟨h0, h⟩) (h' | ⟨h_loc_23187, h'⟩) <;> linarith
  · intro h
    rcases lt_trichotomy u.re 0 with hr | hr | hr
    · exact Or.inl hr
    · refine Or.inr ⟨hr, ?_⟩
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact hi
      · exact absurd (Complex.ext hr hi) hu
      · exact absurd (Or.inr ⟨hr, hi⟩) h
    · exact absurd (Or.inl hr) h

private theorem rotation_iff_argument_shift {v : ℂ} (wed_100 : v ≠ 0) (t : ℝ) :
    complex_parameter_condition (exp (t * I) * v) ↔ angle_condition (t + arg v) := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 wed_100
  have he : exp (t * I) * v = (‖v‖ : ℂ) * exp (((t + arg v : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I v]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  rw [he]
  unfold complex_parameter_condition angle_condition
  simp only [re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    mul_pos_iff_of_pos_left hr, mul_eq_zero, hr.ne', false_or]

private theorem angle_condition_sub_int_mul_two_pi (ψ : ℝ) (n : ℤ) :
    angle_condition (ψ - n * (2 * Real.pi)) ↔ angle_condition ψ := by
  simp only [angle_condition, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]

private theorem angle_condition_iff_le_half_pi {ψ : ℝ} (h1 : -(Real.pi / 2) < ψ) (h2 : ψ ≤ Real.pi + Real.pi / 2) :
    angle_condition ψ ↔ ψ ≤ Real.pi / 2 := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    rcases h2.lt_or_eq with h2 | h2
    · have := Real.cos_neg_of_pi_div_two_lt_of_lt hlt h2
      rcases h with h | ⟨h, _⟩ <;> linarith
    · subst h2
      have hc : Real.cos (Real.pi + Real.pi / 2) = 0 := by
        rw [Real.cos_add_pi_div_two]; simp
      have hs : Real.sin (Real.pi + Real.pi / 2) = -1 := by
        rw [Real.sin_add_pi_div_two]; simp
      rcases h with h | ⟨_, h⟩ <;> linarith
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (Real.cos_pos_of_mem_Ioo ⟨h1, h⟩)
    · subst h
      exact Or.inr ⟨Real.cos_pi_div_two, by rw [Real.sin_pi_div_two]; exact one_pos⟩

private theorem exists_angle_reduction (ψ : ℝ) :
    ∃ n : ℤ, -(Real.pi / 2) < ψ - n * (2 * Real.pi) ∧ ψ - n * (2 * Real.pi) ≤ Real.pi + Real.pi / 2 := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-(Real.pi / 2)) ψ
  rw [← self_sub_toIocDiv_mul] at h
  exact ⟨_, h.1, by linarith [h.2]⟩

theorem not_in_sector_of_rotation {v : ℂ} (wed_100 : v ≠ 0) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hca : c ≤ a + Real.pi) (ha : complex_parameter_condition (exp (a * I) * v)) (hb : ¬complex_parameter_condition (exp (b * I) * v)) :
    ¬complex_parameter_condition (exp (c * I) * v) := by
  rw [rotation_iff_argument_shift wed_100] at ha hb ⊢
  obtain ⟨n, h1, h2⟩ := exists_angle_reduction (a + arg v)
  have ha' := (angle_condition_sub_int_mul_two_pi (a + arg v) n).2 ha
  rw [angle_condition_iff_le_half_pi h1 h2] at ha'
  have hb' : ¬angle_condition (b + arg v - n * (2 * Real.pi)) := fun h =>
    hb ((angle_condition_sub_int_mul_two_pi (b + arg v) n).1 h)
  rw [angle_condition_iff_le_half_pi (ψ := b + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hb'
  intro hc
  have hc' := (angle_condition_sub_int_mul_two_pi (c + arg v) n).2 hc
  rw [angle_condition_iff_le_half_pi (ψ := c + arg v - n * (2 * Real.pi)) (by linarith) (by linarith)] at hc'
  exact hb' (by linarith)

theorem rotation_sector_iff (v : ℂ) (a : ℝ) :
    ∀ᶠ b : ℝ in 𝓝[≤] a, (complex_parameter_condition (exp (b * I) * v) ↔ complex_parameter_condition (exp (a * I) * v)) := by
  rcases eq_or_ne v 0 with rfl | wed_100
  · exact Eventually.of_forall fun _ => by simp only [mul_zero]
  obtain ⟨n, h1, h2⟩ := exists_angle_reduction (a + arg v)
  have h_loc_3471 : ∀ ε : ℝ, 0 < ε → ε ≤ a + arg v - n * (2 * Real.pi) + Real.pi / 2 →
      (Real.pi / 2 < a + arg v - n * (2 * Real.pi) → ε ≤ a + arg v - n * (2 * Real.pi) - Real.pi / 2) →
      ∀ᶠ b : ℝ in 𝓝[≤] a, (complex_parameter_condition (exp (b * I) * v) ↔ complex_parameter_condition (exp (a * I) * v)) := by
    intro ε hε congruent_one_pow hε2
    filter_upwards [Ioc_mem_nhdsLE (show a - ε < a by linarith)] with b hb
    rw [rotation_iff_argument_shift wed_100, rotation_iff_argument_shift wed_100, ← angle_condition_sub_int_mul_two_pi (b + arg v) n,
      ← angle_condition_sub_int_mul_two_pi (a + arg v) n, angle_condition_iff_le_half_pi h1 h2,
      angle_condition_iff_le_half_pi (ψ := b + arg v - n * (2 * Real.pi)) (by linarith [hb.1]) (by linarith [hb.2])]
    constructor
    · intro h
      by_contra h'
      push Not at h'
      linarith [hε2 h', hb.1]
    · intro h
      linarith [hb.2]
  by_cases hψ : a + arg v - n * (2 * Real.pi) ≤ Real.pi / 2
  · exact h_loc_3471 _ (by linarith) le_rfl (fun h => absurd hψ (not_le.2 h))
  · push Not at hψ
    exact h_loc_3471 _ (by linarith) (by linarith [Real.pi_pos]) (fun _ => le_rfl)

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.ComplexReal
