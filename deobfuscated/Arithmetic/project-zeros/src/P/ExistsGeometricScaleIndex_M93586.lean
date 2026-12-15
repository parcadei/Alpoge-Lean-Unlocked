module

public import P.GaloisInfinitePlace_M35235

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace GaloisIntegers

theorem exists_geometric_scale_index {Q : ℕ} (hQ : 2 ≤ Q) {u q : ℝ} (hu : 0 < u) (h_mem_1813 : u ≤ q) :
    ∃ r : ℕ, (Q : ℝ) ^ r * u ≤ q ∧ q < (Q : ℝ) ^ (r + 1) * u := by
  classical
  have h_loc_3705 : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hex : ∃ r : ℕ, q < (Q : ℝ) ^ r * u := by
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (q / u) h_loc_3705
    exact ⟨r, by rwa [div_lt_iff₀ hu] at hr⟩
  have hr₀ : q < (Q : ℝ) ^ Nat.find hex * u := Nat.find_spec hex
  have eva_108 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hr₀
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero eva_108
  refine ⟨r, ?_, by rw [show r + 1 = Nat.find hex by omega]; exact hr₀⟩
  exact not_lt.mp (Nat.find_min hex (show r < Nat.find hex by omega))

theorem specialization_le_card_mul_bound {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} (S : ∀ p : PadicComplexValuation L, EquivariantResidueModel h c p) (s : Finset (PadicComplexValuation L)) {M ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hP : ∀ p ∈ s, ((p.1.P : ℕ) : ℝ) ≤ M) (hlen : ∀ p ∈ s, (S p).len ≤ ℓ) :
    exists_aeval_compatible_specialization S s ≤ s.card * (Real.log M * ℓ) := by
  unfold exists_aeval_compatible_specialization
  calc ∑ p ∈ s, h.log_place_weight p * (S p).len ≤ ∑ _p ∈ s, Real.log M * ℓ := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.pos
        have hlo_200 : 0 ≤ Real.log ((p.1.P : ℕ) : ℝ) := Real.log_natCast_nonneg _
        have hw0 : 0 ≤ h.log_place_weight p := div_nonneg hlo_200 (Nat.cast_nonneg _)
        have hw : h.log_place_weight p ≤ Real.log M := by
          have h_le_912 : Real.log ((p.1.P : ℕ) : ℝ) ≤ Real.log M := Real.log_le_log hP0 (hP p hp)
          refine le_trans ?_ h_le_912
          unfold Ext.log_place_weight
          rcases Nat.eq_zero_or_pos (Fintype.card h.D) with h0 | h0
          · rw [h0, Nat.cast_zero, div_zero]; exact hlo_200
          · exact div_le_self hlo_200 (by exact_mod_cast h0)
        calc h.log_place_weight p * (S p).len ≤ h.log_place_weight p * ℓ := mul_le_mul_of_nonneg_left (hlen p hp) hw0
          _ ≤ Real.log M * ℓ := mul_le_mul_of_nonneg_right hw hℓ
    _ = s.card * (Real.log M * ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]

theorem exists_large_prime_not_dvd_discr (L : Type) [Field L] [NumberField L] :
    ∃ Q : ℕ, Q.Prime ∧ 5 ≤ Q ∧ ¬ (Q : ℤ) ∣ NumberField.discr L := by
  obtain ⟨Q, hQ, hQp⟩ := Nat.exists_infinite_primes (5 + (NumberField.discr L).natAbs)
  refine ⟨Q, hQp, by omega, fun hd => ?_⟩
  have h0 : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
  have h1 : Q ∣ (NumberField.discr L).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
  omega

end GaloisIntegers

end ExtendedRiemannHypothesis_1
