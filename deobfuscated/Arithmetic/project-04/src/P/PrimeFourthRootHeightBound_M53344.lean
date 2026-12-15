module
public import P.PrimeLeWeierstrassHeightBound_M17432
public import P.FourthRootPrimeLe_M44405

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem prime_fourth_root_height_bound_1 (h_loc_7162 : modular_integrality_condition) {K : Type} [Field K] [NumberField K]
    (x : Fin 4 → K) (hx : ∀ k, x k ≠ 0) (h : ℝ) (hh : 0 ≤ h)
    (hsum : ∑ k, ht (x k) ≤ 4 * h + 4 * Real.log 3456) (p : ℕ) (hp : p.Prime) :
    (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ K * weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h *
      (h + log p ^ 3) ∨
    (1000 ≤ p ∧ ∃ (l : ℕ) (q : HeightOneSpectrum (𝓞 K)), l.Prime ∧ 5 ≤ l ∧ l ≠ p ∧ l % 12 = 1 ∧
      (l : ℝ) ≤ weierstrass_height_bound (finrank ℚ K) |(discr K : ℝ)| h ∧ (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) ∧
      Ideal.absNorm q.asIdeal = l ∧ ∀ k, finite_place_order q (x k) = 0) := by
  have hd : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hD : 1 ≤ (discr K).natAbs := Int.natAbs_pos.2 (discr_ne_zero K)
  have hcast : (((discr K).natAbs : ℕ) : ℝ) = |(discr K : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hcast]
  have hp2 := hp.two_le
  by_cases h_le_8525 : p < 1000
  · exact Or.inl (prime_quarter_power_le_height_bound _ _ h p hd hD hh hp2 h_le_8525)
  replace h_le_8525 := not_lt.mp h_le_8525
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hpp : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
      _ = p := Real.rpow_one _
  rcases prime_le_weierstrass_height_bound_1 h_loc_7162 x hx h hh hsum p with
    h_monic_25 | ⟨l, q, hl, h_mem_945, mul_map_div_of_fixed, h_le_1946, hle_127, module_condition_of_extension, hunit⟩
  · rw [← hcast] at h_monic_25
    left
    apply fourth_root_prime_le _ _ h p hd hD hh hp2
    linarith
  · rw [← hcast] at hle_127
    by_cases h3 : (p : ℝ) ^ (1 / 4 : ℝ) ≤ 3 * l
    · left
      apply fourth_root_prime_le _ _ h p hd hD hh hp2
      linarith
    · replace h3 := not_le.mp h3
      exact Or.inr ⟨h_le_8525, l, q, hl, h_mem_945, mul_map_div_of_fixed, h_le_1946, hle_127, h3, module_condition_of_extension, hunit⟩

end Corollaries_1
