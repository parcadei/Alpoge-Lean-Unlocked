import P.UniformCardinalityBoundForPrimeResidue_M51623
import P.WeierstrassDegreeBound_M35681
import P.PrescribedLocalFactors_M01398
import P.EllipticArithmeticCondition_M71870

namespace w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition

open AbcStatement_1 Corollaries_1 NumberField Module Real

def prime_size_threshold (d D : ℕ) : ℕ := (2 ^ 2 ^ (17500 * 2 ^ d) * D) ^ (1920 * d)

theorem weierstrass_bound_le_pow {d : ℕ} {A D : ℝ} (hD : 1 ≤ D) (hA : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ A) (hA1 : 1 ≤ A) :
    weierstrass_bound_1 d D (7 / 6) (A * (1 + log D)) ≤ (A * D) ^ (1920 * d) := by
  have exh_100 : log D ≤ D - 1 := log_le_sub_one_of_pos (by linarith)
  have hle_124 : 0 ≤ log D := log_nonneg hD
  have h1 : (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) ≤ 72 * (A * D) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left exh_100 (by linarith : 0 ≤ A), mul_le_mul hA1 hD zero_le_one (by linarith)]
  have h0 : 0 ≤ (1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6) := div_nonneg (by positivity) (by norm_num)
  have hX : (0 : ℝ) ≤ d ^ 6 * 2 ^ d := by positivity
  have h2 : 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * ((1 + A * (1 + log D)) / (1 - 5 * (7 / 6) / 6)) ^ 2 ≤
      (A * D) ^ 3 :=
    calc _ ≤ 10 ^ 50 * (d : ℝ) ^ 6 * 2 ^ d * D * (72 * (A * D)) ^ 2 := by gcongr
      _ = 72 ^ 2 * 10 ^ 50 * ((d : ℝ) ^ 6 * 2 ^ d) * (D * (A * D) ^ 2) := by ring
      _ ≤ A * (D * (A * D) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith
      _ = (A * D) ^ 3 := by ring
  have h3 : (A * D) ^ (1920 * d) = ((A * D) ^ 3) ^ (640 * d) := by
    rw [← pow_mul, show 3 * (640 * d) = 1920 * d by omega]
  exact (pow_le_pow_left₀ (by positivity) h2 _).trans h3.ge

theorem four_dimensional_moment_bound {d E : ℕ} (hE : 180 + 7 * d ≤ E) : 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 2 ^ E :=
  calc 10 ^ 54 * d ^ 6 * 2 ^ d ≤ 2 ^ 180 * (2 ^ d) ^ 6 * 2 ^ d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6))
    _ = 2 ^ (180 + 7 * d) := by ring
    _ ≤ 2 ^ 2 ^ E := Nat.pow_le_pow_right two_pos (hE.trans Nat.lt_two_pow_self.le)

theorem explicit_etale_solution (d : ℕ) : EtaleSolution d (1 / 6) (2 ^ 2 ^ (17500 * 2 ^ d) : ℕ) := by
  have h : EtaleSolution d (1 / (((5 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ d * (5 + 2)) : ℕ) :=
    w_arith.rational_abc_bound_holds d 5
  rwa [show 2500 * 2 ^ d * (5 + 2) = 17500 * 2 ^ d by ring,
    show (((5 : ℕ) : ℝ) + 1) = 6 by norm_num] at h

variable (F : Type) [Field F] [NumberField F]

theorem weierstrass_bound_le_discr_bound : ∃ c : ℝ, 0 ≤ c ∧ number_field_height_bound_with_two_constants F (7 / 6) c ∧
    weierstrass_bound_1 (finrank ℚ F) |(discr F : ℝ)| (7 / 6) c ≤ prime_size_threshold (finrank ℚ F) (discr F).natAbs := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hd : finrank ℚ F < 2 ^ finrank ℚ F := Nat.lt_two_pow_self
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ 2 ^ (17500 * 2 ^ finrank ℚ F) := ⟨_, rfl⟩
  refine ⟨A * (1 + log |(discr F : ℝ)|), ?_, fun x h0 h1 => ?_, ?_⟩
  · have := log_nonneg hD
    positivity
  · have h := explicit_etale_solution (finrank ℚ F) F rfl x h0 h1
    rwa [← hA, show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
  · refine (weierstrass_bound_le_pow hD ?_ ?_).trans_eq ?_
    · rw [hA]
      exact_mod_cast four_dimensional_moment_bound (by omega)
    · rw [hA]
      exact_mod_cast Nat.one_le_two_pow
    · rw [prime_size_threshold, ← hA, Nat.cast_pow, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]

theorem number_field_curve_bound_of_reduction (h : uniform_weierstrass_height_condition) : elliptic_arithmetic_condition := fun F _ _ W₁ W₂ p h₁ h₂ hp hB hC =>
  have ⟨c, hc, habc, hle⟩ := weierstrass_bound_le_discr_bound F
  h F _ c (by norm_num) (by norm_num) hc habc W₁ W₂ p h₁ h₂ hp (hle.trans_lt (Nat.cast_lt.2 hB)) hC

theorem twenty_le_field_bound {d D : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D) : 20 ≤ prime_size_threshold d D := by
  have h1 : 5 ≤ 17500 * 2 ^ d := le_trans (by norm_num) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos d))
  have h2 : 2 ^ 5 ≤ 2 ^ 2 ^ (17500 * 2 ^ d) :=
    Nat.pow_le_pow_right two_pos (h1.trans Nat.lt_two_pow_self.le)
  exact ((le_trans (by norm_num) h2).trans (Nat.le_mul_of_pos_right _ hD)).trans
    (Nat.le_self_pow (by omega) _)

theorem weierstrass_real_bound_of_reduction (h : mod_prime_surjectivity_of_large_prime_1) (hF : torsion_condition_of_mod_prime_surjectivity) :
    curve_bound_condition prime_size_threshold := fun F _ _ W p hΔ h_loc_15807 hp hB hD =>
  have ⟨c, hc, habc, hle⟩ := weierstrass_bound_le_discr_bound F
  have σ : F →+* ℂ := Classical.arbitrary _
  hF F W p hΔ hp ((twenty_le_field_bound finrank_pos
      (Int.natAbs_pos.2 (discr_ne_zero F))).trans hB.le) hD
    (h F _ c (by norm_num) (by norm_num) hc habc W σ p hΔ (h_loc_15807 σ) hp (hle.trans_lt (Nat.cast_lt.2 hB)))

end w_arith.siegel_family_valued_extension_condition.matrix_subgroup_condition
