module
public import P.TwoCubic_M22568

public section

noncomputable section

namespace Corollaries_1

open Real

private theorem exists_short_integer_combination (α β : ℝ) (hβ : β ≠ 0) :
    ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧ ((m : ℝ) + n * α) ^ 2 + (n * β) ^ 2 ≤ 2 * |β| := by
  have hb : 0 < |β| := abs_pos.mpr hβ
  rcases le_or_gt 1 |β| with h1 | h1
  · exact ⟨1, 0, Or.inl one_ne_zero, by norm_num; linarith⟩
  set s := √|β| with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hb
  have hss : s ^ 2 = |β| := Real.sq_sqrt hb.le
  have hs1 : s < 1 := by
    rw [hs, Real.sqrt_lt' one_pos]; simpa using h1
  set Q : ℕ := ⌊s⁻¹⌋₊ with hQ
  have h_lt_421 : 0 < Q := by
    rw [hQ, Nat.floor_pos]; exact (one_le_inv₀ hs0).mpr hs1.le
  have h_mem_608 : (Q : ℝ) * s ≤ 1 := by
    have := Nat.floor_le (inv_nonneg.mpr hs0.le) (a := s⁻¹)
    rw [← hQ] at this
    calc (Q : ℝ) * s ≤ s⁻¹ * s := by gcongr
      _ = 1 := inv_mul_cancel₀ hs0.ne'
  have h_lt_643 : 1 < ((Q : ℝ) + 1) * s := by
    have := Nat.lt_floor_add_one s⁻¹
    rw [← hQ] at this
    calc (1 : ℝ) = s⁻¹ * s := (inv_mul_cancel₀ hs0.ne').symm
      _ < ((Q : ℝ) + 1) * s := by gcongr
  obtain ⟨j, k, matrix_comparison_of_local_data, h_le_6249, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α h_lt_421
  refine ⟨-j, k, Or.inr matrix_comparison_of_local_data.ne', ?_⟩
  have h_loc_3705 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have h_loc_21736 : ((-j : ℤ) + (k : ℝ) * α) ^ 2 ≤ s ^ 2 := by
    have hlt : 1 / ((Q : ℝ) + 1) < s := by
      rw [div_lt_iff₀ h_loc_3705]; linarith
    have habs : |((-j : ℤ) : ℝ) + (k : ℝ) * α| ≤ s := by
      have : ((-j : ℤ) : ℝ) + (k : ℝ) * α = (k : ℝ) * α - j := by push_cast; ring
      rw [this]; linarith
    calc ((-j : ℤ) + (k : ℝ) * α) ^ 2 = |((-j : ℤ) : ℝ) + (k : ℝ) * α| ^ 2 := (sq_abs _).symm
      _ ≤ s ^ 2 := by gcongr
  have h2' : ((k : ℝ) * β) ^ 2 ≤ s ^ 2 := by
    have hk : (k : ℝ) ≤ Q := by exact_mod_cast h_le_6249
    have h_le_331 : (0 : ℝ) ≤ k := by exact_mod_cast matrix_comparison_of_local_data.le
    have residue_matrix_finset_property : (k : ℝ) * |β| ≤ s := by
      calc (k : ℝ) * |β| = (k : ℝ) * s * s := by rw [mul_assoc, ← sq, hss]
        _ ≤ Q * s * s := by gcongr
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    calc ((k : ℝ) * β) ^ 2 = ((k : ℝ) * |β|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ s ^ 2 := by gcongr
  rw [← hss]; linarith

private theorem exists_short_nonzero_lattice_vector (L : PeriodPair) :
    ∃ v ∈ L.lattice, v ≠ 0 ∧ ‖v‖ ^ 2 ≤ 2 * period_pair_height L := by
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  set z := L.ω₂ / L.ω₁ with hz
  have hω₂ : L.ω₂ = z * L.ω₁ := by rw [hz, div_mul_cancel₀ _ hω₁]
  have has_fderiv_at_im_of_has_deriv_at : z.im ≠ 0 := by
    intro h0
    have hzr : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    have := (LinearIndependent.pair_iff.mp L.indep) z.re (-1) (by
      rw [hω₂, hzr]; simp [Complex.real_smul])
    norm_num at this
  obtain ⟨m, n, hmn, hle⟩ := exists_short_integer_combination z.re z.im has_fderiv_at_im_of_has_deriv_at
  have wed_100 : (m : ℂ) * L.ω₁ + n * L.ω₂ = ((m : ℂ) + n * z) * L.ω₁ := by rw [hω₂]; ring
  have twisted_real_part_cosine_bound : ((m : ℂ) + n * z).re = (m : ℝ) + n * z.re := by simp
  have hIm : ((m : ℂ) + n * z).im = n * z.im := by simp
  have h_loc_876 : period_pair_height L = |z.im| * Complex.normSq L.ω₁ := by
    have : (L.ω₁ * (starRingEnd ℂ) L.ω₂).im = -(z.im * Complex.normSq L.ω₁) := by
      rw [hω₂]; simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]; ring
    rw [period_pair_height, this, abs_neg, abs_mul, abs_of_nonneg (Complex.normSq_nonneg _)]
  refine ⟨(m : ℂ) * L.ω₁ + n * L.ω₂, L.mem_lattice.mpr ⟨m, n, rfl⟩, ?_, ?_⟩
  · rw [wed_100]
    refine mul_ne_zero (fun h ↦ ?_) hω₁
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    rw [hIm, Complex.zero_im] at h1
    rw [twisted_real_part_cosine_bound, Complex.zero_re] at h2
    have hn : (n : ℝ) = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exact absurd h has_fderiv_at_im_of_has_deriv_at
    have hm : (m : ℝ) = 0 := by rw [hn] at h2; simpa using h2
    rcases hmn with h | h
    · exact h (by exact_mod_cast hm)
    · exact h (by exact_mod_cast hn)
  · rw [wed_100, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, twisted_real_part_cosine_bound, hIm,
      h_loc_876]
    have := Complex.normSq_nonneg L.ω₁
    nlinarith

theorem dedekind_weierstrass_theorem : covolume_bound_of_period_lower_bound := by
  intro hS W L hL
  obtain ⟨v, h_loc_6697, height_cons_one_le_sum, h_le_1850⟩ := exists_short_nonzero_lattice_vector L
  have hsize : 0 ≤ complex_curve_height W := le_max_of_le_left (by positivity)
  have hρ := hS W L hL v h_loc_6697 height_cons_one_le_sum
  have hsq : complex_curve_height W ^ (-(1 / 6 : ℝ)) = (complex_curve_height W ^ (-(1 / 12 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsize]; norm_num
  have h0 : 0 ≤ complex_curve_height W ^ (-(1 / 12 : ℝ)) := Real.rpow_nonneg hsize _
  have : (complex_curve_height W ^ (-(1 / 12 : ℝ))) ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  rw [hsq]; linarith

end Corollaries_1
