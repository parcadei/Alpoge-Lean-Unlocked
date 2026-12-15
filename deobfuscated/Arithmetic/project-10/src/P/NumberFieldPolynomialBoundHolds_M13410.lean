module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exists_mod_eq_in_half_open_interval (M : ℕ) (hM : 0 < M) (r : ℤ) (a : ℝ) :
    ∃ n : ℤ, n ≡ r [ZMOD M] ∧ a ≤ n ∧ (n : ℝ) < a + M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have ht : (M : ℝ) * ((a - r) / M) = a - r := by field_simp
  refine ⟨r + M * ⌈(a - r) / M⌉, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-⌈(a - r) / M⌉, by ring⟩
  · have h := mul_le_mul_of_nonneg_left (Int.le_ceil ((a - r) / M)) hM'.le
    push_cast
    linarith
  · have h := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((a - r) / M)) hM'
    push_cast
    linarith

theorem number_field_polynomial_bound_holds : number_field_polynomial_bound_1 := by
  intro M τ c₀ d₀ hM hy1 hy2
  set x := τ.re with hx
  set y := τ.im with hy
  have h_lt_1269 : 0 < M := hM
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hy0 : 0 < y := by linarith
  choose base hbase using exists_mod_eq_in_half_open_interval M h_lt_1269
  set u := Real.sqrt (16 * M / y) with hu
  set v := Real.sqrt (16 * M * y) with wed_100
  set P := ⌊u⌋₊ with hP
  set Q := ⌊v⌋₊ with hQ
  have hu0 : 0 ≤ 16 * (M : ℝ) / y := by positivity
  have height_cons_one_le_sum : 0 ≤ 16 * (M : ℝ) * y := by positivity
  have h_ne_zero_489 : u ^ 2 = 16 * M / y := Real.sq_sqrt hu0
  have h_loc_23247 : v ^ 2 = 16 * M * y := Real.sq_sqrt height_cons_one_le_sum
  have hu2 : 2 ≤ u := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hy0]; nlinarith)
  have polynomial_span_condition_holds : 2 ≤ v := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have huv : u * v = 16 * M := by
    have h : (u * v) ^ 2 = (16 * M) ^ 2 := by
      rw [mul_pow, h_ne_zero_489, h_loc_23247]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h
  have h_loc_14659 : (P : ℝ) ≤ u := Nat.floor_le (Real.sqrt_nonneg _)
  have h_loc_18077 : (Q : ℝ) ≤ v := Nat.floor_le (Real.sqrt_nonneg _)
  have h_le_2622 : (2 : ℝ) ≤ P := by exact_mod_cast Nat.le_floor (by exact_mod_cast hu2)
  have h_loc_24762 : (2 : ℝ) ≤ Q := by exact_mod_cast Nat.le_floor (by exact_mod_cast polynomial_span_condition_holds)
  have h_loc_23301 : u < P + 1 := Nat.lt_floor_add_one u
  have h_loc_6778 : v < Q + 1 := Nat.lt_floor_add_one v
  have h_lt_500 : (P : ℝ) ^ 2 * y ≤ 16 * M := by
    have h : (P : ℝ) ^ 2 ≤ 16 * M / y := by rw [← h_ne_zero_489]; gcongr
    rwa [le_div_iff₀ hy0] at h
  have h_loc_13201 : (Q : ℝ) ^ 2 ≤ 16 * M * y := by rw [← h_loc_23247]; gcongr
  have hPQ : 2 * M + 1 ≤ P * Q := by
    have h_le_5535 : 2 * u ≤ 3 * P := by linarith
    have h_loc_19789 : 2 * v ≤ 3 * Q := by linarith
    have h_loc_102 : (2 * u) * (2 * v) ≤ (3 * P) * (3 * Q) :=
      mul_le_mul h_le_5535 h_loc_19789 (by linarith) (by positivity)
    have : (2 * M + 1 : ℝ) ≤ P * Q := by nlinarith
    exact_mod_cast this
  set c : ℕ → ℤ := fun j => base c₀ (-((M : ℝ) * P) / 2) + M * j with hc
  set g : ℕ × ℕ → ℤ × ℤ := fun p =>
    (c p.1, base d₀ (-((c p.1 : ℝ) * x) - M * Q / 2) + M * p.2) with hg
  have h_loc_5860 : (M : ℤ) ≠ 0 := by exact_mod_cast h_lt_1269.ne'
  have hginj : Function.Injective g := by
    rintro ⟨j, k⟩ ⟨j', k'⟩ h
    simp only [hg, hc, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hj : (j : ℤ) = j' := mul_left_cancel₀ h_loc_5860 (by linarith)
    have hj' : j = j' := by exact_mod_cast hj
    subst hj'
    have hk : (k : ℤ) = k' := mul_left_cancel₀ h_loc_5860 (by linarith)
    have hk' : k = k' := by exact_mod_cast hk
    rw [hk']
  refine ⟨((Finset.range P ×ˢ Finset.range Q).image g).erase 0, ?_, ?_⟩
  · have h1 := Finset.pred_card_le_card_erase (s := (Finset.range P ×ˢ Finset.range Q).image g) (a := 0)
    rw [Finset.card_image_of_injective _ hginj, Finset.card_product, Finset.card_range,
      Finset.card_range] at h1
    omega
  intro w hw
  rw [Finset.mem_erase, Finset.mem_image] at hw
  obtain ⟨hw0, ⟨j, k⟩, hjk, rfl⟩ := hw
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjk
  obtain ⟨hj, hk⟩ := hjk
  refine ⟨hw0, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, Int.add_modulus_mul_modEq_iff.mpr (hbase _ _).1, ?_⟩
  obtain ⟨-, hc1, nor_101⟩ := hbase c₀ (-((M : ℝ) * P) / 2)
  obtain ⟨-, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩ := hbase d₀ (-((c j : ℝ) * x) - M * Q / 2)
  have hj1 : (j : ℝ) + 1 ≤ P := by exact_mod_cast Nat.succ_le_of_lt hj
  have val_151 : (k : ℝ) + 1 ≤ Q := by exact_mod_cast Nat.succ_le_of_lt hk
  have h_loc_17493 := mul_le_mul_of_nonneg_left hj1 (Nat.cast_nonneg M)
  have hMk := mul_le_mul_of_nonneg_left val_151 (Nat.cast_nonneg M)
  have h_loc_10619 : (0 : ℝ) ≤ M * j := by positivity
  have h_lt_715 : (0 : ℝ) ≤ M * k := by positivity
  have hcj : ((c j : ℤ) : ℝ) = base c₀ (-((M : ℝ) * P) / 2) + M * j := by simp [hc]
  set exists_continuous_polynomial_divided_difference : ℤ := base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k with h_diff_20
  have h_loc_11989 : (exists_continuous_polynomial_divided_difference : ℝ) = base d₀ (-((c j : ℝ) * x) - M * Q / 2) + M * k := by simp [h_diff_20]
  have h_loc_19875 : ((c j : ℝ)) ^ 2 ≤ ((M : ℝ) * P / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have h_loc_12723 : ((c j : ℝ) * x + exists_continuous_polynomial_divided_difference) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := by
    apply sq_le_sq' <;> linarith
  have hnorm : ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((exists_continuous_polynomial_divided_difference : ℤ) : ℂ)‖ ^ 2 =
      ((c j : ℝ) * y) ^ 2 + ((c j : ℝ) * x + exists_continuous_polynomial_divided_difference) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hx, hy]
    ring
  show ‖((c j : ℤ) : ℂ) * (τ : ℂ) + ((exists_continuous_polynomial_divided_difference : ℤ) : ℂ)‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * y
  rw [hnorm]
  have h1 : ((c j : ℝ) * y) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * y) ^ 2 = (c j : ℝ) ^ 2 * y ^ 2 := by ring
      _ ≤ ((M : ℝ) * P / 2) ^ 2 * y ^ 2 := by gcongr
      _ = (M : ℝ) ^ 2 / 4 * ((P : ℝ) ^ 2 * y) * y := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M) * y := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  have h2 : ((c j : ℝ) * x + exists_continuous_polynomial_divided_difference) ^ 2 ≤ 4 * (M : ℝ) ^ 3 * y :=
    calc ((c j : ℝ) * x + exists_continuous_polynomial_divided_difference) ^ 2 ≤ ((M : ℝ) * Q / 2) ^ 2 := h_loc_12723
      _ = (M : ℝ) ^ 2 / 4 * (Q : ℝ) ^ 2 := by ring
      _ ≤ (M : ℝ) ^ 2 / 4 * (16 * M * y) := by gcongr
      _ = 4 * (M : ℝ) ^ 3 * y := by ring
  linarith

end Corollaries_1
