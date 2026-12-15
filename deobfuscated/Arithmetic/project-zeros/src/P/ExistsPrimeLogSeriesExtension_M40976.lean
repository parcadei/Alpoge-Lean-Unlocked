module

public import P.GaloisPrimeSeriesExpansion_M21109
public import P.CyclotomicArithFrob_M90871
public import P.SumCyclotomicCharacterEqZero_M03196
public import P.PrimeTsumEqLseries_M42143

@[expose] public section

namespace com_125.InvariantPolynomialCorrespondence

open NumberField

theorem exists_prime_log_series_extension (hB : dirichlet_continuation_condition_1) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, h_loc_11510⟩ := exists_differentiable_prime_remainder (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (cyclotomic_galois_character N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, cyclotomic_galois_character N χ c * (galois_prime_weight (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have hlt_101 : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have h_le_1119 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have h_mem_816 : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have h_loc_6042 : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd h_le_1119 h; omega
    have h_loc_2611 : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd hlt_101 (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [sum_cyclotomic_character_prime_weight N χ hp h_loc_6042 h_loc_2611, sub_self]
  have hdiff := differentiable_lseries_finite_prime_support h_mem_816
  refine ⟨fun w => G w - LSeries (com_125.lseries_deriv_coeff g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have h_le_1830 : LSeriesSummable (com_125.lseries_deriv_coeff f₂) w := by
    have h := com_125.summable_log_mul_deriv_coeff (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, com_125.lseries_deriv_coeff, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have h_le_7824 : LSeriesSummable (com_125.lseries_deriv_coeff g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, com_125.lseries_deriv_coeff_zero_off h_mem_816 hn]
  have hsplit : com_125.lseries_deriv_coeff f₁ = com_125.lseries_deriv_coeff f₂ + com_125.lseries_deriv_coeff g := by
    funext n
    simp only [com_125.lseries_deriv_coeff, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := com_125.prime_tsum_eq_lseries f₁ w
  have h₂ := com_125.prime_tsum_eq_lseries f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (com_125.lseries_deriv_coeff g) w = _
  rw [h_loc_11510 w hw, sum_cyclotomic_character_eq_zero hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add h_le_1830 h_le_7824]
  ring

end com_125.InvariantPolynomialCorrespondence
