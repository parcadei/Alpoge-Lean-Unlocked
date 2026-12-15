import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.SumExEqIteDvd_M71685
import P.ErhDirichletSeriesCondition_M38374

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

omit [NumberField K] [NumberField L] [IsGalois K L] in
private lemma exists_maximal_ideal_over (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 K) = p := by
  have := hp
  obtain ⟨Q, h_monic_31, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  exact ⟨Q, h_monic_31, hQ.over.symm⟩

private lemma ideal_character_apply (χ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (h : (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun (Q.under (𝓞 K)) ≠ 0 ∨ Q.inertia Gal(L/K) = ⊥) :
    (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun (Q.under (𝓞 K)) = (χ σ : ℂ) := by
  have hs := (erh_dirichlet_series_condition K L χ).choose_spec.1 Q σ hσ
  change (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun _ = _ at hs
  split_ifs at hs with hc
  · exact hs
  · exfalso
    rcases h with h | h
    · exact h hs
    · apply hc
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      simp [hg]

theorem character_apply_frobenius (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (h_loc_2301 : ¬ two_operator_vanishing_principle.ideal_galois_condition K L p) :
    (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun p = (χ (two_operator_vanishing_principle.frobenius_scaling_of_pow_mem_subring K L p) : ℂ) := by
  obtain ⟨Q, h_monic_31, hQ⟩ := exists_maximal_ideal_over (L := L) p hp
  have := h_monic_31
  have combine_arithmetic_bounds := two_operator_vanishing_principle.inertia_eq_bot_1 h_loc_2301 Q hQ
  have hfr := two_operator_vanishing_principle.exists_prime_above hab hp h_loc_2301 Q hQ
  have h := ideal_character_apply χ Q _ hfr (Or.inr combine_arithmetic_bounds)
  rw [hQ] at h
  exact h

theorem ideal_galois_of_character_moduli (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (χ : Gal(L/K) →* ℂˣ) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hle : (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus ≤ p) : two_operator_vanishing_principle.ideal_galois_condition K L p := by
  by_contra h_loc_2301
  have eva_108 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h1 := character_apply_frobenius hab χ p hp h_loc_2301
  have h0 : (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun p ≠ 0 := by
    rw [h1]
    exact Units.ne_zero _
  have hcop : IsCoprime p (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus := by
    by_contra h
    exact h0 (((is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).eq_zero_iff p eva_108).2 h)
  rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
  exact hp.ne_top hcop

theorem ideal_character_pow_eq_one {n : ℕ} (hn : ∀ σ : Gal(L/K), σ ^ n = 1) (χ : Gal(L/K) →* ℂˣ)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (hcop : IsCoprime I (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).modulus) :
    (is_admissible_shift.ideal_character_of_galois_character erh_dirichlet_series_condition χ).toFun I ^ n = 1 := by
  set c := is_admissible_shift.ideal_character_of_galois_character (K := K) (L := L) erh_dirichlet_series_condition χ
  have hprime : ∀ p : Ideal (𝓞 K), p.IsMaximal → c.toFun p ≠ 0 → c.toFun p ^ n = 1 := by
    intro p hp hp0
    obtain ⟨Q, h_monic_31, hQ⟩ := exists_maximal_ideal_over (L := L) p hp
    have := h_monic_31
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
    have h := ideal_character_apply χ Q σ hσ (Or.inl (by rw [hQ]; exact hp0))
    rw [hQ] at h
    rw [h, ← Units.val_pow_eq_pow_val, ← map_pow, hn, map_one, Units.val_one]
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ x hx =>
    rw [Ideal.isUnit_iff] at hx
    rw [hx, c.map_top, one_pow]
  | h₃ a p ha hp ih =>
    have hpa : IsCoprime p c.modulus := IsCoprime.of_mul_left_left hcop
    have idempotent_1 : IsCoprime a c.modulus := IsCoprime.of_mul_left_right hcop
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have projection_intertwines_matrix : p.IsMaximal :=
      Ideal.IsPrime.isMaximal ((Ideal.prime_iff_isPrime hp0).1 hp) hp0
    have hcp : c.toFun p ≠ 0 := fun h => ((c.eq_zero_iff p hp0).1 h) hpa
    rw [c.map_mul, mul_pow, hprime p projection_intertwines_matrix hcp, ih ha idempotent_1, one_mul]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
