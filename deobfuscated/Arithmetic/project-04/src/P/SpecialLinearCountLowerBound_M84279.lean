module
public import P.CountMulInversion_M54384
public import P.SumResidueCountsLeMatrixCount_M83015
public import P.LogarithmicFactorLeFourthRoot_M18204
public import P.SumPrimesLowerBound_M54601
public import P.LargeParameterDivisionBounds_M80328

@[expose] public section

namespace ModularMatrixArithmetic

private theorem count_lower_bound_of_large_scale {p : ℕ} [hpf : Fact p.Prime]
    (G : Matrix (Fin 2) (Fin 2) (ZMod p)) (hG : G.det = 1) (hG₀ : G 1 0 ≠ 0) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤ count_1 p G T := by
  classical
  have hp := hpf.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨h_le_4220, hpL⟩ := large_parameter_division_bounds hp2 hT hT₀
  have h_ne_zero_522 : 2 * p * (T / (2 * p)) ≤ T := Nat.mul_div_le T (2 * p)
  have h_mem_1944 : T < 2 * p * (T / (2 * p) + 1) := by
    have h1 := Nat.div_add_mod T (2 * p)
    have h2 := Nat.mod_lt T (show 0 < 2 * p by omega)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  set L := T / (2 * p) with hL
  set P := (Finset.Ioc (L / 8) L).filter Nat.Prime with hP
  have h_loc_3566 : ∀ l ∈ P, l.Prime ∧ 2 * p < l ∧ L + 1 ≤ 8 * l ∧ l ≤ L := by
    intro l hl
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hl
    exact ⟨hl.2, by omega, by omega, hl.1.2⟩
  have h_mem_360 : ∀ l ∈ P, (l : ZMod p) ≠ 0 := by
    intro l hl
    obtain ⟨mul_map_div_of_fixed, mat_106, -, -⟩ := h_loc_3566 l hl
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp mul_map_div_of_fixed).1 hdvd
    omega
  have h_loc_21738 : ∀ l ∈ P, polynomial_list_entry p (G 1 0) l * l ≤ T := by
    intro l hl
    obtain ⟨-, -, -, h_loc_18130⟩ := h_loc_3566 l hl
    have h1 : polynomial_list_entry p (G 1 0) l * l ≤ 2 * p * l :=
      Nat.mul_le_mul_right _ (residue_index_lt_twice_prime (G 1 0) l).le
    have h2 : 2 * p * l ≤ 2 * p * L := Nat.mul_le_mul_left _ h_loc_18130
    omega
  have h_iff_20 : ∀ l ∈ P, T ≤ 17 * p * l := by
    intro l hl
    obtain ⟨-, -, h_loc_9582, -⟩ := h_loc_3566 l hl
    have h1 : 2 * p * (L + 1) ≤ 2 * p * (8 * l) := Nat.mul_le_mul_left _ h_loc_9582
    have h2 : 2 * p * (8 * l) ≤ 17 * p * l := by
      have e1 : 2 * p * (8 * l) = 16 * (p * l) := by ring
      have e2 : 17 * p * l = 17 * (p * l) := by ring
      omega
    omega
  have hs : ∀ c ∈ P.image (fun l => polynomial_list_entry p (G 1 0) l * l),
      2 ≤ c ∧ c ≤ T ∧ (c : ZMod p) = G 1 0 := by
    intro c hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨mul_map_div_of_fixed, -, -, -⟩ := h_loc_3566 l hl
    refine ⟨?_, h_loc_21738 l hl, cast_residue_quotient_mul _ (h_mem_360 l hl)⟩
    have h1 := prime_le_residue_index p (G 1 0) l
    have h2 := mul_map_div_of_fixed.two_le
    calc 2 ≤ 1 * 2 := by norm_num
      _ ≤ polynomial_list_entry p (G 1  0) l * l := Nat.mul_le_mul (by omega) h2
  have h_loc_18314 := sum_residue_counts_le_matrix_count G hG (isUnit_iff_ne_zero.2 hG₀) _ hs
  rw [Finset.sum_image fun l hl l' hl' h => indexed_polynomial_mul_inj_on_primes (G 1 0)
    ⟨(h_loc_3566 l hl).1, (h_loc_3566 l hl).2.1.le⟩ ⟨(h_loc_3566 l' hl').1, (h_loc_3566 l' hl').2.1.le⟩ h] at h_loc_18314
  have hper : ∀ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) ≤
      residue_matrix_count p (polynomial_list_entry p (G 1 0) l * l) (G 0 0) (G 1 1) := by
    intro l hl
    obtain ⟨mul_map_div_of_fixed, mat_106, -, -⟩ := h_loc_3566 l hl
    exact logarithmic_factor_le_fourth_root hp mul_map_div_of_fixed mat_106 hG₀ (h_loc_21738 l hl)
      (logarithmic_factor_le_quarter_power hp2 hT hT₀ (h_iff_20 l hl)) _ _
  have hk : (0 : ℝ) < 3 * p * (Nat.log 2 p + 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  calc (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2)
      ≤ (L : ℝ) ^ 2 / (64 * Real.log L) / (3 * p * (Nat.log 2 p + 2)) :=
        truncation_log_ratio_bound hp2 hT hT₀
    _ ≤ (∑ l ∈ P, (l : ℝ)) / (3 * p * (Nat.log 2 p + 2)) := by
        gcongr
        exact Nat.sum_primes_lower_bound h_le_4220
    _ = ∑ l ∈ P, (l : ℝ) / (3 * p * (Nat.log 2 p + 2)) := Finset.sum_div _ _ _
    _ ≤ ∑ l ∈ P, (residue_matrix_count p (polynomial_list_entry p (G 1 0) l * l) (G 0 0) (G 1 1) : ℝ) :=
        Finset.sum_le_sum hper
    _ ≤ count_1 p G T := by exact_mod_cast h_loc_18314

theorem special_linear_count_lower_bound {p : ℕ} [Fact p.Prime] (g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) {T : ℕ}
    (hT : p ^ 12 ≤ T) (hT₀ : 2 ^ 800 ≤ T) :
    (T : ℝ) ^ 2 / (1000 * p ^ 3 * Real.log T ^ 2) ≤
      count_1 p (g : Matrix (Fin 2) (Fin 2) (ZMod p)) T := by
  have dif_105 : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 := g.det_coe
  by_cases h : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0
  · rw [← count_mul_inversion]
    refine count_lower_bound_of_large_scale _ ?_ ?_ hT hT₀
    · rw [Matrix.det_mul, dif_105, Matrix.det_fin_two_of]
      ring
    · have h2 := dif_105
      rw [Matrix.det_fin_two, h, mul_zero, sub_zero] at h2
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, h,
        zero_mul, mul_one, zero_add]
      exact right_ne_zero_of_mul (h2 ▸ one_ne_zero)
  · exact count_lower_bound_of_large_scale _ dif_105 h hT hT₀

end ModularMatrixArithmetic
