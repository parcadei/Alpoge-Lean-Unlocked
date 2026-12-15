module
public import P.IntegerPolynomialBoundCondition_M80389
public import P.RealPolynomialCondition_M48449

@[expose] public section

namespace Corollaries_1

open Real Polynomial AbcStatement_1 NumberField

private lemma radical_le_self_2 {m : ℕ} (hm : 0 < m) : naturalRadical_1 m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma prime_index_mul_pow_le {b F : ℤ} (h : b * F ≠ 0) :
    (naturalRadical_1 (b * F).natAbs : ℝ) ≤ |(b : ℝ)| * |(F : ℝ)| := by
  have h1 : naturalRadical_1 (b * F).natAbs ≤ (b * F).natAbs := radical_le_self_2 (Int.natAbs_pos.2 h)
  have h2 : ((b * F).natAbs : ℝ) = |(b : ℝ)| * |(F : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, abs_mul]
  rw [← h2]
  exact_mod_cast h1

def number_field_polynomial_bound_spec (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n j : ℕ) (f : ℤ[X]), (f.map (Int.castRingHom ℚ)).Separable → f.natDegree = n →
    ∀ transform_lift_condition_1 : ℕ, 2 ≤ transform_lift_condition_1 → (∀ i, |f.coeff i| ≤ (transform_lift_condition_1 : ℤ)) → ∀ a b : ℤ, IsCoprime a b →
      differential_exactness f a b ≠ 0 →
        max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) ≤
          (transform_lift_condition_1 : ℝ) ^ A n j * |(differential_exactness f a b : ℝ)|

def indexed_field_bound (M : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ := M n j

theorem ring_bound_of_integer_bound {M : ℕ → ℕ → ℕ} (h : integer_polynomial_bound_condition M) :
    number_field_polynomial_bound_spec (indexed_field_bound M) := by
  intro n j f hsep exists_weighted_homogeneous_monic_relation transform_lift_condition_1 h_loc_6203 h_loc_16179 a b hab hF
  subst exists_weighted_homogeneous_monic_relation
  have h_loc_18571 : (2 : ℝ) ≤ transform_lift_condition_1 := by exact_mod_cast h_loc_6203
  have h_loc_13261 : (1 : ℝ) ≤ (transform_lift_condition_1 : ℝ) ^ indexed_field_bound M f.natDegree j :=
    one_le_pow₀ (by linarith)
  have h_le_7016 : 1 ≤ |(differential_exactness f a b : ℝ)| := by
    have : (1 : ℤ) ≤ |differential_exactness f a b| := Int.one_le_abs hF
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    have ha : IsUnit a := isCoprime_zero_right.1 hab
    have harnack_imaginary_part : |(a : ℝ)| = 1 := by
      rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
    rw [harnack_imaginary_part, Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.one_rpow]
    exact one_le_mul_of_one_le_of_one_le h_loc_13261 h_le_7016
  · set H := max |(a : ℝ)| |(b : ℝ)| with hH
    have hbF : b * differential_exactness f a b ≠ 0 := mul_ne_zero hb hF
    have h1 := h f hsep transform_lift_condition_1 j h_loc_6203 h_loc_16179 a b hab hbF
    have hb1 : 1 ≤ |(b : ℝ)| := by
      have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      exact_mod_cast this
    have h_mem_1670 : |(b : ℝ)| ≤ H := le_max_right _ _
    have h_ne_zero_173 : 0 < H := by linarith
    have h_loc_1568 := prime_index_mul_pow_le hbF
    have h2 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
        (transform_lift_condition_1 : ℝ) ^ indexed_field_bound M f.natDegree j * |(differential_exactness f a b : ℝ)| * H := by
      calc H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1))
          ≤ (transform_lift_condition_1 : ℝ) ^ M f.natDegree j * (naturalRadical_1 (b * differential_exactness f a b).natAbs : ℝ) := h1
        _ ≤ (transform_lift_condition_1 : ℝ) ^ M f.natDegree j * (|(b : ℝ)| * |(differential_exactness f a b : ℝ)|) := by
          gcongr
        _ ≤ (transform_lift_condition_1 : ℝ) ^ M f.natDegree j * (H * |(differential_exactness f a b : ℝ)|) := by
          gcongr
        _ = (transform_lift_condition_1 : ℝ) ^ indexed_field_bound M f.natDegree j * |(differential_exactness f a b : ℝ)| * H := by
          rw [indexed_field_bound]; ring
    have h3 : H ^ ((f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1)) =
        H ^ ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) * H := by
      rw [show (f.natDegree : ℝ) - 1 - 1 / ((j : ℝ) + 1) =
          ((f.natDegree : ℝ) - 2 - 1 / ((j : ℝ) + 1)) + 1 by ring, Real.rpow_add h_ne_zero_173, Real.rpow_one]
    rw [h3] at h2
    exact le_of_mul_le_mul_right h2 h_ne_zero_173

theorem computable_number_field_polynomial_bound_1 {M : ℕ → ℕ → ℕ} (hM : Computable₂ M) :
    Computable₂ (indexed_field_bound M) := by
  exact hM

theorem number_field_polynomial_bound_mono {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) (n j : ℕ) :
    indexed_field_bound M n j ≤ indexed_field_bound M' n j := by
  exact hMM' n j

theorem real_polynomial_condition_of_integer_bound {A : ℕ → ℕ → ℕ} (h : number_field_polynomial_bound_spec A) :
    real_polynomial_condition := by
  intro n ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  refine ⟨2 * (A n j : ℝ), ?_⟩
  intro f hsep exists_weighted_homogeneous_monic_relation transform_lift_condition_1 h_loc_6203 h_loc_16179 a b hab hF
  set N : ℕ := ⌈transform_lift_condition_1⌉₊ with hN
  have h_le_1672 : transform_lift_condition_1 ≤ N := Nat.le_ceil transform_lift_condition_1
  have hN2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_trans h_loc_6203 h_le_1672
    exact_mod_cast this
  have h_le_7277 : ∀ i, |f.coeff i| ≤ (N : ℤ) := by
    intro i
    have : |(f.coeff i : ℝ)| ≤ (N : ℝ) := le_trans (h_loc_16179 i) h_le_1672
    exact_mod_cast this
  have h1 := h n j f hsep exists_weighted_homogeneous_monic_relation N hN2 h_le_7277 a b hab hF
  have hle_101 : 1 ≤ max |(a : ℝ)| |(b : ℝ)| := by
    by_cases hb : b = 0
    · subst hb
      have ha : IsUnit a := isCoprime_zero_right.1 hab
      have harnack_imaginary_part : |(a : ℝ)| = 1 := by
        rcases Int.isUnit_iff.1 ha with rfl | rfl <;> simp
      rw [harnack_imaginary_part]
      exact le_max_left _ _
    · have : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
      have : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast this
      exact le_trans this (le_max_right _ _)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (n : ℝ) - 2 - ε ≤ (n : ℝ) - 2 - 1 / ((j : ℝ) + 1) := by
    have : 1 / ((j : ℝ) + 1) < ε := hj
    linarith
  have h_le_6503 : (N : ℝ) ≤ transform_lift_condition_1 ^ (2 : ℝ) := by
    have hlt : (N : ℝ) < transform_lift_condition_1 + 1 := Nat.ceil_lt_add_one (by linarith)
    rw [Real.rpow_two]
    nlinarith
  have h_le_5760 : (N : ℝ) ^ A n j ≤ transform_lift_condition_1 ^ (2 * (A n j : ℝ)) := by
    rw [Real.rpow_mul (by linarith), Real.rpow_natCast]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_6503 _
  calc max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - ε)
      ≤ max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 2 - 1 / ((j : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le hle_101 parabolic_lie_automorphism_exp_of_nilpotent_ad
    _ ≤ (N : ℝ) ^ A n j * |(differential_exactness f a b : ℝ)| := h1
    _ ≤ transform_lift_condition_1 ^ (2 * (A n j : ℝ)) * |(differential_exactness f a b : ℝ)| := by
      gcongr

end Corollaries_1
