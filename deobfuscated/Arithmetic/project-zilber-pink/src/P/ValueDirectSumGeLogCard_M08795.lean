import Mathlib
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

theorem krull_dimension_eq_eight : ringKrullDim GeneratedDegreeBound = 8 := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

theorem exists_mul_prime_pow_le_of_minimal {R : Type} [CommRing R] [IsNoetherianRing R] (I p : Ideal R)
    (hp : p ∈ I.minimalPrimes) : ∃ e : R, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I := by
  classical
  have hpP : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing R I
  let S := hfin.toFinset.erase p
  let A : Ideal R := S.inf id
  have hA : ¬ A ≤ p := by
    intro h
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' hpP).1 h
    have hq' := Finset.mem_erase.1 hq
    have hqm : q ∈ I.minimalPrimes := hfin.mem_toFinset.1 hq'.2
    exact hq'.1 (le_antisymm hqp (hp.2 hqm.1 hqp))
  obtain ⟨e, h_mem_1801, hep⟩ := SetLike.not_le_iff_exists.1 hA
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (le_refl I.radical)
    (IsNoetherian.noetherian I.radical)
  refine ⟨e ^ c, fun h => hep (hpP.mem_of_pow_mem _ h), c, ?_⟩
  rw [← Ideal.span_singleton_pow, ← mul_pow]
  refine le_trans (Ideal.pow_right_mono ?_ c) hc
  rw [← Ideal.sInf_minimalPrimes]
  refine le_sInf fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_le_right
  · have h_mem_1460 : q ∈ S := Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩
    refine le_trans (Ideal.mul_le_left (I := Ideal.span {e}) (J := p)) ?_
    rw [Ideal.span_singleton_le_iff_mem]
    exact (Finset.inf_le h_mem_1460 : A ≤ id q) h_mem_1801

theorem value_direct_sum_ge_log_card (I : ℕ → Ideal GeneratedDegreeBound) (q : Ideal GeneratedDegreeBound) (hmono : ∀ r < 9, I r ≤ I (r + 1))
    (h_loc_9509 : ∀ r < 9, ¬ ∃ p : Ideal GeneratedDegreeBound, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q) :
    ∀ n ≤ 9, ∀ P ∈ (I n).minimalPrimes, P ≤ q →
      ∃ s : LTSeries (PrimeSpectrum GeneratedDegreeBound), s.length = n ∧ s.last.asIdeal = P := by
  intro n
  induction n with
  | zero =>
    intro _ P hP _
    exact ⟨RelSeries.singleton _ ⟨P, hP.1.1⟩, rfl, rfl⟩
  | succ n ih =>
    intro hn P hP h_loc_3991
    have : P.IsPrime := hP.1.1
    obtain ⟨P', hP', h_arg_7491⟩ :=
      Ideal.exists_minimalPrimes_le ((hmono n (by omega)).trans hP.1.2)
    by_cases heq : P' = P
    · exact absurd ⟨P', hP', heq ▸ hP.1.2, h_arg_7491.trans h_loc_3991⟩ (h_loc_9509 n (by omega))
    · obtain ⟨s, hs, exists_bounded_automorphy_factor_1⟩ := ih (by omega) P' hP' (h_arg_7491.trans h_loc_3991)
      have hlt : s.last < ⟨P, hP.1.1⟩ := by
        change s.last.asIdeal < P
        rw [exists_bounded_automorphy_factor_1]
        exact lt_of_le_of_ne h_arg_7491 heq
      exact ⟨s.snoc ⟨P, hP.1.1⟩ hlt, by simp [hs], by simp⟩

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

theorem weierstrass_polynomial_differential_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_differential_condition_3 := by
  intro I q hq hmono h_loc_102
  by_contra hno
  have h_loc_9509 : ∀ r < 9, ¬ ∃ p : Ideal GeneratedDegreeBound, p ∈ (I r).minimalPrimes ∧ I (r + 1) ≤ p ∧ p ≤ q := by
    rintro r hr ⟨p, hp, h1, h2⟩
    obtain ⟨e, he, c, hc⟩ := exists_mul_prime_pow_le_of_minimal (I r) p hp
    exact hno ⟨r, hr, p, hp.1.1, h1, h2, e, he, c, hc⟩
  obtain ⟨P, hP, h_loc_3991⟩ := Ideal.exists_minimalPrimes_le h_loc_102
  obtain ⟨s, hs, -⟩ := value_direct_sum_ge_log_card I q hmono h_loc_9509 9 le_rfl P hP h_loc_3991
  have h := Order.LTSeries.length_le_krullDim s
  rw [hs] at h
  have h_loc_9582 : Order.krullDim (PrimeSpectrum GeneratedDegreeBound) = 8 := krull_dimension_eq_eight
  rw [h_loc_9582] at h
  exact absurd h (by decide)

end residue_matrix_condition_6.WeierstrassPolynomials_1
