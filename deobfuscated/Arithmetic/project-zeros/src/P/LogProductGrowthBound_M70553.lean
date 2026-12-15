module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel.ArchimedeanPlace

theorem log_product_growth_bound : ∃ C : ℝ, 0 < C ∧ ∀ R Θ extension_set_of_finset : ℝ, 1 ≤ R → 0 ≤ Θ → 100 ≤ extension_set_of_finset →
    ∃ ν : ℕ, (3 * R * (1 + Θ)) ^ 2 ≤ 2 ^ ν ∧
      8 + ν * extension_set_of_finset * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
        C * extension_set_of_finset * R * Real.log (2 * R * (1 + Θ)) ^ 2 := by
  refine ⟨200, by norm_num, ?_⟩
  intro R Θ extension_set_of_finset hR hΘ hc
  have hlo_118 : (0 : ℝ) ≤ R := by linarith
  have h_loc_5105 : 0 ≤ R * Θ := mul_nonneg hlo_118 hΘ
  set Y := 3 * R * (1 + Θ) with hY
  set X := 2 * R * (1 + Θ) with hX
  have h_le_5584 : 3 ≤ Y := by rw [hY]; nlinarith
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have h_lt_1171 : 0 < Y := by linarith
  have h_lt_565 : 0 < X := by linarith
  have hYX : Y ≤ 2 * X := by rw [hY, hX]; nlinarith
  have hex : ∃ n : ℕ, Y ^ 2 ≤ 2 ^ n := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Y ^ 2) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, hn.le⟩
  classical
  obtain ⟨ν, hν, h_arg_5143⟩ : ∃ ν : ℕ, Y ^ 2 ≤ 2 ^ ν ∧ ∀ m < ν, ¬ Y ^ 2 ≤ 2 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have h_loc_5653 : ν ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hν
    nlinarith
  have height_linear_forms_le : (2 : ℝ) ^ ν ≤ 2 * Y ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, ν = k + 1 := ⟨ν - 1, by omega⟩
    have hk := h_arg_5143 k (by omega)
    push_neg at hk
    rw [pow_succ]
    linarith
  refine ⟨ν, hν, ?_⟩
  have ha : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have dependent_of_height_axioms : Real.log 2 ≤ Real.log X := (Real.log_le_log_iff (by norm_num) h_lt_565).2 hX2
  have hlo_200 : 0 ≤ Real.log X := by linarith
  have h_loc_3706 : Real.log Y ≤ Real.log 2 + Real.log X := by
    rw [← Real.log_mul (by norm_num) h_lt_565.ne']
    exact (Real.log_le_log_iff h_lt_1171 (by linarith)).2 hYX
  have h_le_5633 : (ν : ℝ) * Real.log 2 ≤ 3 * Real.log 2 + 2 * Real.log X := by
    have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).2 height_linear_forms_le
    rw [Real.log_mul (by norm_num) (pow_pos h_lt_1171 2).ne', Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hK : Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤ 8 * Real.log X := by
    have he : (2 : ℝ) ^ (ν + 1) * (3 * R) * (1 + Θ) = 2 * 2 ^ ν * Y := by rw [hY]; ring
    rw [he, Real.log_mul (by positivity) h_lt_1171.ne', Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    linarith
  have h_loc_23017 : (ν : ℝ) * Real.log X ≤ 7.25 * Real.log X ^ 2 := by
    have h1 : (ν : ℝ) * Real.log 2 * Real.log X ≤ (3 * Real.log 2 + 2 * Real.log X) * Real.log X :=
      mul_le_mul_of_nonneg_right h_le_5633 hlo_200
    have h2 : (ν : ℝ) * Real.log X * 0.6931471803 ≤ (ν : ℝ) * Real.log X * Real.log 2 :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    have h3 : Real.log 2 * Real.log X ≤ Real.log X * Real.log X := mul_le_mul_of_nonneg_right dependent_of_height_axioms hlo_200
    nlinarith
  have hP : (100 : ℝ) ≤ extension_set_of_finset * R := by nlinarith
  have exc_100 : (0.48 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  have hPl : (100 : ℝ) * 0.48 ≤ extension_set_of_finset * R * Real.log X ^ 2 :=
    mul_le_mul hP exc_100 (by norm_num) (by linarith)
  have hA : (ν : ℝ) * extension_set_of_finset * (3 * R) * Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) ≤
      (ν : ℝ) * extension_set_of_finset * (3 * R) * (8 * Real.log X) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  have hB : extension_set_of_finset * R * ((ν : ℝ) * Real.log X) ≤ extension_set_of_finset * R * (7.25 * Real.log X ^ 2) :=
    mul_le_mul_of_nonneg_left h_loc_23017 (by linarith)
  nlinarith

end ExtendedRiemannHypothesis_1.EquivariantResidueModel.ArchimedeanPlace
