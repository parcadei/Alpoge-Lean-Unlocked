module
public import P.ExistsRightInverseMinorBound_M08549

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisFamily
open com_125.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem orbit_log_bound {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c) {M : ℕ} {T d : ℝ} (h_loc_22210 : 100 ≤ T)
    (hn : (G.n : ℝ) ≤ T + 1) (hd : 0 ≤ d) (hM : G.M 0 ≤ M) (hQR : G.is_conjugate_at_level ≤ G.B₀) (exh_100 : d * Real.log M ≤ T) :
    ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ T ^ 20 := by
  have pol_110 : 1 ≤ T := by linarith
  have h_le_2943 : G.B₀ ≤ M := (Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)).trans hM
  have hx : G.S * G.u * G.B₀ * G.is_conjugate_at_level ≤ M ^ 3 := by
    have h1 : G.S * G.B₀ = G.M 0 := by simp only [IntegralBasisPrimeParameters.S, IntegralBasisPrimeParameters.M, Nat.sub_zero]
    have h2 : G.u ≤ M := (Nat.le_of_dvd G.base_bound_pos G.prime_pow_dvd).trans h_le_2943
    have h3 : G.is_conjugate_at_level ≤ M := hQR.trans h_le_2943
    calc G.S * G.u * G.B₀ * G.is_conjugate_at_level = (G.S * G.B₀) * G.u * G.is_conjugate_at_level := by ring
      _ ≤ M * M * M := by rw [h1]; gcongr
      _ = M ^ 3 := by ring
  have hx0 : 0 < G.S * G.u * G.B₀ * G.is_conjugate_at_level :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos G.q₀.2.pos _) (pow_pos G.q₀.2.pos _)) G.base_bound_pos)
      (Nat.pos_of_ne_zero (NeZero.ne G.is_conjugate_at_level))
  have hl : Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have h0 : (0 : ℝ) < ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := by exact_mod_cast hx0
    have hc : ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) ≤ (M : ℝ) ^ 3 := by exact_mod_cast hx
    refine (Real.log_le_log h0 hc).trans (le_of_eq ?_)
    rw [Real.log_pow]
    norm_num
  have abv_100 := mul_le_mul_of_nonneg_left hl hd
  have h7 : d * (3 * Real.log (M : ℝ)) ≤ 3 * T := by linarith only [exh_100]
  have h_loc_9582 : (G.n : ℝ) + 2 ≤ 2 * T := by linarith only [hn, h_loc_22210]
  have h_loc_102 : 0 ≤ d * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ) := by exact_mod_cast hx0
    exact mul_nonneg hd (Real.log_nonneg this)
  calc ((G.n : ℝ) + 2) * d * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ)
      = ((G.n : ℝ) + 2) * (d * Real.log ((G.S * G.u * G.B₀ * G.is_conjugate_at_level : ℕ) : ℝ)) := by ring
    _ ≤ (2 * T) * (3 * T) := mul_le_mul h_loc_9582 (abv_100.trans h7) h_loc_102 (by positivity)
    _ = 6 * T ^ 2 := by ring
    _ ≤ T * T ^ 2 := by gcongr; linarith
    _ = T ^ 3 := by ring
    _ ≤ T ^ 20 := pow_le_pow_right₀ pol_110 (by norm_num)

theorem orbit_bound_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c) (hn : 1 ≤ G.n) (k : ℕ) :
    G.MonotoneOrbitBounds k ≤ G.M 0 := by
  simp only [IntegralBasisPrimeParameters.MonotoneOrbitBounds, IntegralBasisPrimeParameters.M, Nat.sub_zero]
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right G.q₀.2.pos
  have h1 : 2 * G.e * (G.n - k - 1) ≤ 2 * G.e * (G.n - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : G.e + 2 * G.e * (G.n - 1) ≤ 2 * G.e * G.n := by
    obtain ⟨m, hm⟩ : ∃ m, G.n = m + 1 := ⟨G.n - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    ring_nf
    omega
  omega

theorem modulus_le_initial {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c) (k : ℕ) : G.M k ≤ G.M 0 := by
  simp only [IntegralBasisPrimeParameters.M, Nat.sub_zero]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right G.q₀.2.pos (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

end com_125.Field.Quantitative_1.GaloisFamily
