import P.FixedPairDecomposition_M00017

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.LaurentSeriesSupport

variable {k : Type} [Field k]

theorem laurent_condition_iff {a : ℕ} {y : k⸨X⸩} :
    laurent_series_condition a y ↔ y ≠ 0 ∧ y.order = -(a : ℤ) ∧ y.leadingCoeff = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y ≠ 0 := fun h => by simp [h] at h1
    have hle : y.order ≤ -(a : ℤ) :=
      HahnSeries.order_le_of_coeff_ne_zero (by rw [h1]; exact one_ne_zero)
    have has_independent_restrictions : -(a : ℤ) ≤ y.order := by
      by_contra h
      exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (not_le.mp h))
    have ho : y.order = -(a : ℤ) := le_antisymm hle has_independent_restrictions
    exact ⟨hy, ho, by rw [HahnSeries.leadingCoeff_eq, ho, h1]⟩
  · rintro ⟨hy, ho, hl⟩
    refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (ho ▸ hn)⟩
    rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

theorem laurent_series_condition_mul {a b : ℕ} {x y : k⸨X⸩} (hx : laurent_series_condition a x) (hy : laurent_series_condition b y) : laurent_series_condition (a + b) (x * y) := by
  rw [laurent_condition_iff] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨hy0, hyo, uniform_points_of_field_descent⟩ := hy
  refine ⟨mul_ne_zero hx0 hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hx0 hy0, hxo, hyo]; push_cast; ring
  · rw [HahnSeries.leadingCoeff_mul, hxl, uniform_points_of_field_descent, one_mul]

theorem laurent_series_condition_pow {a : ℕ} {x : k⸨X⸩} (hx : laurent_series_condition a x) (n : ℕ) : laurent_series_condition (a * n) (x ^ n) := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero]
    exact ⟨by simp, fun m hm => by
      simp only [CharP.cast_eq_zero, neg_zero] at hm
      simp [HahnSeries.coeff_one, hm.ne]⟩
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact laurent_series_condition_mul ih hx

theorem laurent_condition_of_mul {a b : ℕ} {y z : k⸨X⸩} (hab : b ≤ a) (hx : laurent_series_condition a (y * z)) (hz : laurent_series_condition b z) :
    laurent_series_condition (a - b) y := by
  rw [laurent_condition_iff] at *
  obtain ⟨hx0, hxo, hxl⟩ := hx
  obtain ⟨h_loc_8439, h_ne_208, h_le_1280⟩ := hz
  have hy0 : y ≠ 0 := fun h => hx0 (by simp [h])
  refine ⟨hy0, ?_, ?_⟩
  · rw [HahnSeries.order_mul hy0 h_loc_8439, h_ne_208] at hxo
    push_cast [hab]; linarith
  · rw [HahnSeries.leadingCoeff_mul, h_le_1280, mul_one] at hxl; exact hxl

theorem root_eq_one_of_positive_order {e : k⸨X⸩} {n : ℕ} (he : laurent_series_condition 0 e) (hn : (n : k) ≠ 0) (ten_101 : e ^ n = 1) :
    e = 1 := by
  have hsum : (∑ i ∈ Finset.range n, e ^ i) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : k⸨X⸩ => x.coeff 0) h
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_zero] at h0
    have hc : ∀ i, (e ^ i).coeff 0 = 1 := fun i => by
      have := (laurent_series_condition_pow he i).1
      simpa using this
    simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
    exact hn h0
  have h := geom_sum_mul e n
  rw [ten_101, sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hsum)

theorem exists_homogeneous_power_certificate {g : ℕ} (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_series_condition j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), T ^ j = Y j := by
  have h0 : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h1 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have h_mem_1528 := hY _ h0
  have h_le_6454 := hY _ h1
  have h_ne_zero_954 : Y (2 * g) ≠ 0 := (laurent_condition_iff.mp h_mem_1528).1
  set T := Y (2 * g + 1) * (Y (2 * g))⁻¹ with h_arg_14208
  have hT : T * Y (2 * g) = Y (2 * g + 1) := by rw [h_arg_14208, mul_assoc, inv_mul_cancel₀ h_ne_zero_954, mul_one]
  have hTm : laurent_series_condition 1 T := by
    have := laurent_condition_of_mul (a := 2 * g + 1) (b := 2 * g) (by omega) (hT ▸ h_le_6454) h_mem_1528
    simpa using this
  have polynomial_relation_iff : T ^ (2 * g) = Y (2 * g) := by
    have e := hrel _ h0
    have : T ^ (2 * g) * Y (2 * g) ^ (2 * g) = Y (2 * g) * Y (2 * g) ^ (2 * g) := by
      rw [← mul_pow, hT, ← e, pow_succ, mul_comm]
    exact mul_right_cancel₀ (pow_ne_zero _ h_ne_zero_954) this
  have combined_bound_eq : T ^ (2 * g + 1) = Y (2 * g + 1) := by rw [pow_succ, polynomial_relation_iff, mul_comm, hT]
  refine ⟨T, hTm, fun j hj => ?_⟩
  have h_loc_547 : laurent_series_condition j (T ^ j) := by simpa using laurent_series_condition_pow hTm j
  have h_ne_zero_1082 : T ^ j ≠ 0 := (laurent_condition_iff.mp h_loc_547).1
  set e := Y j * (T ^ j)⁻¹ with h_arg_11472
  have he : e * T ^ j = Y j := by rw [h_arg_11472, mul_assoc, inv_mul_cancel₀ h_ne_zero_1082, mul_one]
  have hem : laurent_series_condition 0 e := by
    have := laurent_condition_of_mul (a := j) (b := j) le_rfl (he ▸ hY j hj) h_loc_547
    simpa using this
  have ten_101 : e ^ (2 * g + 1) = 1 := by
    have h := hrel j hj
    rw [← he, mul_pow, ← combined_bound_eq, ← pow_mul, ← pow_mul, mul_comm j] at h
    exact (mul_eq_right₀ (pow_ne_zero _ (laurent_condition_iff.mp hTm).1)).mp h
  rw [← he, root_eq_one_of_positive_order hem hn ten_101, one_mul]

theorem subalgebra_fiber_estimate {g : ℕ} (A : Subalgebra k k⸨X⸩) (hn : ((2 * g + 1 : ℕ) : k) ≠ 0) (Y : ℕ → k⸨X⸩)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ A ∧ laurent_series_condition j (Y j))
    (hrel : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ^ (2 * g + 1) = Y (2 * g + 1) ^ j) :
    ∃ T : k⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ A := by
  obtain ⟨T, hT, hTY⟩ := exists_homogeneous_power_certificate hn Y (fun j hj => (hY j hj).2) hrel
  refine ⟨T, hT, fun j hj => ?_⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj' : j ≤ 4 * g + 1
    · rw [hTY j ⟨hj, hj'⟩]; exact (hY j ⟨hj, hj'⟩).1
    · have e : j = (2 * g + 1) + (j - (2 * g + 1)) := by omega
      rw [e, pow_add]
      exact A.mul_mem (by rw [hTY _ ⟨by omega, by omega⟩]; exact (hY _ ⟨by omega, by omega⟩).1)
        (ih _ (by omega) (by omega))

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.LaurentSeriesSupport
