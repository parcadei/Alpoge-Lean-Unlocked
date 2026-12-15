module
public import P.CoordinatesOfWeightOperator_M75473

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4

open ExtendedRiemannHypothesis_1.CutOutInWeight_1

def geometric_root_certificate (η : ℝ) (r : ℕ) (k₀ : ℤ) : RootEnumerationCertificate := fun j k =>
  if (k₀ ≤ k ∧ k < integer_threshold η) ∧ j < r then 1 else 0

theorem threshold_affine_relations (η : ℝ) (r : ℕ) (k₀ : ℤ) : (geometric_root_certificate η r k₀).AffineRelationSystem r k₀ (integer_threshold η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [geometric_root_certificate]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [geometric_root_certificate]; split_ifs <;> simp
  · simp only [geometric_root_certificate]; split_ifs with h
    · omega
    · rfl
  · simp only [geometric_root_certificate] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem root_certificate_of_admissible_scale_1 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : AdmissibleScale Φ β r) (j : ℕ) (k : ℤ) : root_certificate_of_scale_1 (β := β) h η k₀ x j k ≤ geometric_root_certificate η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (scale_threshold β r : ℝ≥0) := by
    have : 1 ≤ scale_threshold β r := by unfold scale_threshold; omega
    exact_mod_cast this
  set ω := matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ (x.1.2 : ℕ) with hω
  have eq_zero_of_vanish_on_rays : ∀ i j k, r ≤ j → matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k = 0 := by
    intro i j k hj
    simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, matrix_family_prime_weight_condition.exists_integral_adjoint_separator r i j k ≤ 1 := by
    intro i j k
    simp only [matrix_family_prime_weight_condition.exists_integral_adjoint_separator]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have h_loc_17721 : ω j k ≤ 1 := by
    simp only [hω, matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have h_loc_968 : (¬ (k₀ ≤ k ∧ k < integer_threshold η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact eq_zero_of_vanish_on_rays _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [root_certificate_of_scale_1, reindex_root_certificate, geometric_root_certificate]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : transform_root_certificate h η β r k₀ ω j k ≤ 1 := by
      simp only [transform_root_certificate]; split_ifs
      · exact h_loc_17721
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : coordinate_field_const h η β r k₀ ω j k ≤ 2 * r := by
      simp only [coordinate_field_const]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left h_loc_17721 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ ω j k + coordinate_field_const h η β r k₀ ω j k
        ≤ ((coordinates_of_weight_operator β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (scale_threshold β r : ℝ≥0) := by
        rw [mul_one]
        have : coordinates_of_weight_operator β r - (x.2 : ℕ) + 2 * r ≤ scale_threshold β r := by unfold scale_threshold; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := h_loc_968 (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : transform_root_certificate h η β r k₀ ω j k = 0 := by
      simp only [transform_root_certificate]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : coordinate_field_const h η β r k₀ ω j k = 0 := by
      simp only [coordinate_field_const]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueMeasure_4
