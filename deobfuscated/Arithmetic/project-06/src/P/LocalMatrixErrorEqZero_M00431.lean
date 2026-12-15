import P.IdealPowClassNumberIsPrincipal_M66891
import P.LocalMatrixErrorAddBound_M50993

namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

section
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

private theorem local_matrix_error_eq_zero (p : Nat.Primes) {x : 𝓞 𝔽} {m : ℤ} (hx : x ≠ 0) (hm : m ≠ 0)
    (projection_intertwines_matrix : ¬ ((p : ℕ) : ℤ) ∣ m) (hxm : x ∣ (m : 𝓞 𝔽)) : A.local_matrix_error p (integral_multiplication_matrix ω ι x) (E.st.e ι S) = 0 := by
  obtain ⟨y, hy⟩ := hxm
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hy
    exact hm hy
  have h := local_matrix_error_add_bound E S p hx hy0
  rw [← hy, finite_rank_valuation_bound E S p hm, padicValInt.eq_zero_of_not_dvd projection_intertwines_matrix] at h
  simp only [Nat.cast_zero, zero_mul, ENNReal.ofReal_zero] at h
  exact (add_eq_zero.1 h.symm).1

private theorem local_matrix_error_pow (p : Nat.Primes) {x : 𝓞 𝔽} (hx : x ≠ 0) (k : ℕ) :
    A.local_matrix_error p (integral_multiplication_matrix ω ι (x ^ k)) (E.st.e ι S) = k * A.local_matrix_error p (integral_multiplication_matrix ω ι x) (E.st.e ι S) := by
  induction k with
  | zero =>
    have h := finite_rank_valuation_bound E S p (q := 1) one_ne_zero
    simpa using h
  | succ k ih =>
    rw [pow_succ, local_matrix_error_add_bound E S p (pow_ne_zero k hx) hx, ih]
    push_cast
    ring
end

theorem prime_distribution_condition_holds_1 : prime_distribution_condition_11 := by
  intro char differential_membership_iff A 𝔽 _ _ ω E ℓ ι _ _ S a hS ha
  show A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S) = _
  have hw : A.GeneratedSublattice (E.st.e ι S) := (differential_membership_iff A 𝔽 ω E).1 ι S hS
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have has_matrix_derivative_at_ratio : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  have h_lt_973 : 0 < Real.log (ℓ : ℕ) := Real.log_pos (by exact_mod_cast hℓ.one_lt)
  obtain ⟨h, M, α, β, m, hh, hab, hα, hm, h_le_3233, hβ⟩ := exists_prime_power_decomposition (ℓ : ℕ) hℓ ha
  have hα0 : α ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, zero_mul])
  have h_ne_zero_1056 : β ≠ 0 := by
    rintro rfl
    exact pow_ne_zero h ha (by rw [hab, mul_zero])
  have tβ := local_matrix_error_eq_zero E S ℓ h_ne_zero_1056 hm h_le_3233 hβ
  have h_loc_2612 : ((ℓ : ℕ) : ℤ) ^ M ≠ 0 := pow_ne_zero _ (by exact_mod_cast hℓ.ne_zero)
  have h_loc_21744 : α ∣ ((((ℓ : ℕ) : ℤ) ^ M : ℤ) : 𝓞 𝔽) := by
    push_cast
    exact hα
  have tα : ∀ p : Nat.Primes, p ≠ ℓ → A.local_matrix_error p (integral_multiplication_matrix ω ι α) (E.st.e ι S) = 0 := by
    intro p hp
    refine local_matrix_error_eq_zero E S p hα0 h_loc_2612 ?_ h_loc_21744
    intro hdvd
    have h' : (p : ℕ) ∣ (ℓ : ℕ) ^ M := by exact_mod_cast hdvd
    exact hp (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 hℓ).1 (p.2.dvd_of_dvd_pow h')))
  have h_loc_11398 : Algebra.norm ℤ α ∣ ((ℓ : ℕ) : ℤ) ^ (M * finrank ℚ 𝔽) := by
    obtain ⟨γ, hγ⟩ := h_loc_21744
    refine ⟨Algebra.norm ℤ γ, ?_⟩
    rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      pow_mul]
  have h_loc_20015 : (Algebra.norm ℤ α).natAbs ∣ (ℓ : ℕ) ^ (M * finrank ℚ 𝔽) := by
    have := Int.natAbs_dvd_natAbs.2 h_loc_11398
    rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ).1 h_loc_20015
  have h_loc_731 : padicValInt (ℓ : ℕ) (Algebra.norm ℤ α) = j := by
    rw [padicValInt, hj, padicValNat.prime_pow]
  have h_loc_11354 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ((ℓ : ℕ) : ℝ) ^ j := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, hj]
    push_cast
    rfl
  have h_loc_15409 : log_residue_norm α = j * Real.log (ℓ : ℕ) / finrank ℚ 𝔽 := by
    rw [log_residue_norm, derivation_finset_prod, h_loc_11354, max_eq_right (one_le_pow₀ (by exact_mod_cast hℓ.one_lt.le)), Real.log_pow]
  have hτ := log_residue_norm_formula E S char hw hα0
  rw [DenseRationalPlaceSystem.local_component_lifting, tsum_eq_single ℓ (fun p hp => by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, tα p hp, ENNReal.toReal_zero, mul_zero]),
    DenseRationalPlaceSystem.matrix_weight_eq_to_real, h_loc_15409] at hτ
  have hα' : (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι α) (E.st.e ι S)).toReal = j * Fin_101.eta_100 S := by
    field_simp at hτ
    nlinarith [hτ]
  have ten_101 := local_matrix_error_pow E S ℓ ha h
  rw [hab, local_matrix_error_add_bound E S ℓ hα0 h_ne_zero_1056, tβ, add_zero] at ten_101
  have h_loc_17422 : (h : ℝ) * (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S)).toReal = j * Fin_101.eta_100 S := by
    rw [← hα', ten_101, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have h_loc_5238 : ¬ ((ℓ : ℕ) : ℤ) ∣ Algebra.norm ℤ β := by
    intro hdvd
    obtain ⟨γ, hγ⟩ := hβ
    have h1 : Algebra.norm ℤ β ∣ m ^ finrank ℚ 𝔽 := by
      refine ⟨Algebra.norm ℤ γ, ?_⟩
      rw [← map_mul, ← hγ, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap, RingOfIntegers.rank]
    exact h_le_3233 ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow (hdvd.trans h1))
  have h_ne_zero_53 : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have wed_100 : h * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by
    have e := congrArg (fun z => padicValInt (ℓ : ℕ) (Algebra.norm ℤ z)) hab
    simp only [map_mul, map_pow] at e
    rw [padicValInt.mul (Algebra.norm_ne_zero_iff.2 hα0) (Algebra.norm_ne_zero_iff.2 h_ne_zero_1056), h_loc_731,
      padicValInt.eq_zero_of_not_dvd h_loc_5238, add_zero, padicValInt, Int.natAbs_pow,
      padicValNat.pow] at e
    rw [← e]
    rfl
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have key : (A.local_matrix_error ℓ (integral_multiplication_matrix ω ι a) (E.st.e ι S)).toReal =
      padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) * Fin_101.eta_100 S := by
    have hv' : (h : ℝ) * padicValInt (ℓ : ℕ) (Algebra.norm ℤ a) = j := by exact_mod_cast wed_100
    apply mul_left_cancel₀ hh'.ne'
    rw [h_loc_17422, ← hv']
    ring
  rw [← key, ENNReal.ofReal_toReal (local_matrix_error_ne_top_1 E S hw ℓ a)]

end w_arith.AllDegreesForm_1
