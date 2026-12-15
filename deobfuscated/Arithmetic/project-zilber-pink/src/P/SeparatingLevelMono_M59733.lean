import Mathlib
import P.SquareCornerBounds_M61624

set_option autoImplicit false

namespace finite_scale_index.finitary_prime_condition
open Matrix

theorem separating_level_mono {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : SeparatingLevelCoordinates v r A) (hr : r ≤ r') : SeparatingLevelCoordinates v r' A := fun i j => (h i j).trans hr

theorem inv_prime_pow_le_padic_norm_three {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ level_ne_one)).trans h2

theorem linear_family_bound_mono {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) r ≤ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨evr_100, blm_100⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, separating_level_mono a2 h⟩, ⟨evr_100, separating_level_mono blm_100 h⟩⟩⟩

theorem level_coordinates_conjugate {n l : ℕ} [Fact l.Prime] (m : ℕ) (r : ℝ) (k t : GL (Fin n) ℚ_[l])
    (hk : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |r| (k.1 - 1)) (ht : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ m) t) :
    SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ m * |r| * (l : ℝ) ^ m) ((t⁻¹ * k * t).1 - 1) := by
  have e : (t⁻¹ * k * t).1 - 1 = (t⁻¹).1 * (k.1 - 1) * t.1 := by
    rw [mul_sub, sub_mul, mul_one, Units.inv_mul, Units.val_mul, Units.val_mul]
  rw [e]
  exact (ht.2.mul hk (by positivity) (abs_nonneg r)).mul ht.1 (by positivity) (by positivity)

theorem bounded_conjugate_of_normalized_inverse {n : ℕ} (L : IntegralLieBracket n) {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m)
    (k t : GL (Fin n) ℚ_[l]) (hk : k ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (3 * m))⁻¹) (h_le_4013 : t ∈ G L ℚ_[l])
    (ht : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ m) t) : t⁻¹ * k * t ∈ prime_level_subgroup_1 L l := by
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have val : (l : ℝ) ^ m * |((l : ℝ) ^ (3 * m))⁻¹| * (l : ℝ) ^ m = ((l : ℝ) ^ m)⁻¹ := by
    rw [abs_of_nonneg (by positivity), show 3 * m = m + m + m by ring, pow_add, pow_add]
    have : (0 : ℝ) < (l : ℝ) ^ m := by positivity
    field_simp
  have base : ∀ k' ∈ bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) ((l : ℝ) ^ (3 * m))⁻¹,
      SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) 1 (t⁻¹ * k' * t).1 ∧ SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) := by
    intro k' hk'
    obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hk'
    obtain ⟨⟨_, a2⟩, _⟩ := (Submonoid.mem_units_iff _ _).1 hu
    have b := level_coordinates_conjugate m _ k' t a2 ht
    rw [val] at b
    have b' : SeparatingLevelCoordinates (exists_homogeneous_polynomial_over_algebra l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * k' * t).1 - 1) :=
      separating_level_mono b (by rw [abs_of_nonneg (norm_nonneg _)]; exact inv_prime_pow_le_padic_norm_three m h3)
    refine ⟨?_, b'⟩
    have : (t⁻¹ * k' * t).1 = 1 + ((t⁻¹ * k' * t).1 - 1) := by abel
    rw [this]
    exact SeparatingLevelCoordinates.add separating_identity (separating_level_mono b (inv_le_one_of_one_le₀ (one_le_pow₀ level_ne_one)))
  have h_loc_213 : k ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hk).1
  refine Subgroup.mem_inf.2 ⟨(G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem ((G L ℚ_[l]).inv_mem h_le_4013) h_loc_213) h_le_4013,
    (Submonoid.mem_units_iff _ _).2 ⟨base k hk, ?_⟩⟩
  rw [show (t⁻¹ * k * t)⁻¹ = t⁻¹ * k⁻¹ * t by group]
  exact base k⁻¹ ((bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).inv_mem hk)

theorem valuation_extension_property_6 : valuation_power_relation_over_basis := by
  intro n L l _ δ w t e m ht hb h3
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have level_ne_one : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have h_le_4013 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 ht).1
  have ist_101 : ((l : ℝ) ^ (3 * m))⁻¹ ≤ ((l : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ level_ne_one (by omega))
  have a3 : |((l : ℝ) ^ (3 * m))⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact ist_101.trans (inv_prime_pow_le_padic_norm_three m h3)
  have a1 : |((l : ℝ) ^ m)⁻¹| ≤ |‖(3 : ℚ_[l])‖| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact inv_prime_pow_le_padic_norm_three m h3
  refine ⟨⟨le_rfl, linear_family_bound_mono L a3, linear_family_bound_mono L a1, h_le_4013, hb⟩, ?_, ?_⟩
  · refine ⟨{(QuotientGroup.mk (1 : rational_transform_condition_1 n l) : rational_transform_condition_1 n l ⧸ prime_level_subgroup_1 L l)}, (Finset.card_singleton _).le, ?_, ?_⟩
    · intro k hk o ho
      rw [Finset.mem_singleton] at ho ⊢
      subst ho
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa using (prime_level_subgroup_1 L l).inv_mem (Subgroup.mem_inf.1 hk).1
    · intro k hk
      have c := bounded_conjugate_of_normalized_inverse L m h3 k t hk h_le_4013 hb
      refine ⟨t, ht, ?_, 1, (arithmetic_matrix_subgroup L ℚ_[l]).one_mem, by simpa using c⟩
      rw [Finset.mem_singleton, QuotientGroup.eq]
      simpa using (prime_level_subgroup_1 L l).inv_mem c
  · refine ⟨{1}, Finset.card_singleton _, ?_⟩
    intro k hk
    rw [Finset.mem_singleton] at hk
    subst hk
    refine ⟨(bounded_linear_family L (exists_homogeneous_polynomial_over_algebra l) _).one_mem, ⟨1, (arithmetic_matrix_subgroup L ℚ_[l]).one_mem, by simp⟩, ?_⟩
    intro k' hk' _ _ _ _
    rw [Finset.mem_singleton] at hk'
    exact hk'.symm

end finite_scale_index.finitary_prime_condition
