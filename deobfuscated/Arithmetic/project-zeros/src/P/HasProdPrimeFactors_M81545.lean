module

public import P.GaloisSeries_M82919
public import P.ToMatrixEqDiagonalOfEigenbasis_M41335
public import P.FrobeniusPowSubPowMem_M43301
public import P.HasProdExpTsumFibers_M34660
public import P.TwoLeAbsNormMaximalIdeal_M24581

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem two_le_abs_norm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem norm_abs_norm_cpow_lt_one (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := two_le_abs_norm v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem has_prod_prime_factors [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, local_representation_factor_condition ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (galois_series (cyclotomic_galois_character ρ) s)) := by
  choose Q hQ h_loc_18077 σ hσ A hA h_loc_6093 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, prime_power_term (cyclotomic_galois_character ρ) s (v, j)) := by
    intro v
    have hz := norm_abs_norm_cpow_lt_one v hs
    have ten_101 : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [ten_101, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, h_loc_21868⟩ := exists_has_sum_trace_powers (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have h_loc_5629 : (fun j : ℕ => prime_power_term (cyclotomic_galois_character ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [prime_power_term]
      rw [representation_at_prime_above ρ v (Q v) (hQ v) (h_loc_18077 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [h_loc_5629, hw.tsum_eq, h_loc_21868, h_loc_6093 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, prime_power_term (cyclotomic_galois_character ρ) s (v, j)) from funext key]
  exact has_prod_exp_tsum_fibers (prime_power_term (cyclotomic_galois_character ρ) s) (summable_prime_power_term (cyclotomic_galois_character ρ) hs)

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
