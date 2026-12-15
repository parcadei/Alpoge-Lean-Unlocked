import P.CoreHypotheses_M83913

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open w_arith.PolynomialLinearAlgebra_1.Genus_1 HahnSeries

variable {R : Type} [CommRing R]

private theorem coeff_of_power_series_of_neg (q : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ R q).coeff n = 0 := by
  rw [ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨m, rfl⟩
  simp at hn
  omega

private theorem laurent_eq_shift_power_series (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with h | h
  · rw [coeff_of_power_series_of_neg _ h, hx _ (by omega)]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem single_pow_mul_single_neg_eq_one (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem single_one_initial_coefficients :
    (single (1 : ℤ) (1 : R)).coeff 1 = 1 ∧ ∀ n < (1 : ℤ), (single (1 : ℤ) (1 : R)).coeff n = 0 := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [coeff_single_of_ne (by omega)]

private theorem root_eq_one_of_positive_order {a : ℕ} (hunit : IsUnit (a : R)) {v : PowerSeries R}
    (height_cons_one_le_sum : PowerSeries.constantCoeff v = 1) (hva : v ^ a = 1) : v = 1 := by
  have h_loc_24468 := geom_sum_mul v a
  rw [hva, sub_self] at h_loc_24468
  have hsum : IsUnit (∑ i ∈ Finset.range a, v ^ i) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [map_sum, height_cons_one_le_sum] using hunit
  exact sub_eq_zero.mp ((hsum.mul_right_eq_zero).mp h_loc_24468)

theorem local_period_chart_of_reduction : compatible_ring_elements := by
  intro hex h_loc_23921 R _ a y ha hunit hy
  have hs := single_one_initial_coefficients (R := R)
  have hsa := single_pow_mul_single_neg_eq_one (R := R) a
  have bounded_field_representation_one : ((1 : Rˣ) : R) = 1 := Units.val_one
  have uniq : ∀ Φ₁ Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩, has_unit_multiplier 1 Φ₁ → Φ₁ y = single (-(a : ℤ)) 1 → has_unit_multiplier 1 Φ₂ →
      Φ₂ y = single (-(a : ℤ)) 1 → Φ₂ = Φ₁ := by
    intro Φ₁ Φ₂ h₁ h_arg_5431 h₂ h_arg_14092
    have h₁s : has_unit_multiplier 1⁻¹ Φ₁.symm := (((h_loc_23921 R).2 1).2 Φ₁ h₁).1
    have hθ : has_unit_multiplier 1 (Φ₁.symm.trans Φ₂) := by
      have := (((h_loc_23921 R).2 1⁻¹).2 Φ₁.symm h₁s).2.1 1 Φ₂ h₂
      rwa [inv_one, one_mul] at this
    set θ := Φ₁.symm.trans Φ₂ with h_arg_9025
    have h_loc_1157 : θ (single (-(a : ℤ)) 1) = single (-(a : ℤ)) 1 := by
      rw [h_arg_9025, AlgEquiv.trans_apply, ← h_arg_5431, AlgEquiv.symm_apply_apply, h_arg_14092, h_arg_5431]
    set t := θ (single 1 1) with ht
    have htc := hθ 1 (single 1 1) hs.2
    have htV := laurent_eq_shift_power_series t 1 htc.1
    set V := PowerSeries.mk fun n : ℕ => t.coeff (n + 1) with h_arg_13208
    have hV0 : PowerSeries.constantCoeff V = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_arg_13208, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, ht, htc.2, hs.1]
      simp
    have global_bound_of_local_estimates : t ^ a * single (-(a : ℤ)) 1 = 1 := by
      rw [ht, ← map_pow, ← h_loc_1157, ← map_mul, hsa, map_one]
    have polynomial_degree_condition_holds_11 : V ^ a = 1 := by
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [map_pow, map_one]
      rw [htV, mul_pow] at global_bound_of_local_estimates
      calc ofPowerSeries ℤ R V ^ a
          = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) * ofPowerSeries ℤ R V ^ a := by
            rw [hsa, one_mul]
        _ = 1 := by rw [← global_bound_of_local_estimates]; ring
    have hV : V = 1 := root_eq_one_of_positive_order hunit hV0 polynomial_degree_condition_holds_11
    have polynomial_criterion_of_level_bounds : θ (single 1 1) = single 1 1 := by
      rw [← ht, htV, hV, (ofPowerSeries ℤ R).map_one, mul_one]
    have h_loc_21866 : θ = AlgEquiv.refl :=
      (hex R 1 (single 1 1) (by rw [bounded_field_representation_one]; exact hs.1) hs.2).unique ⟨hθ, polynomial_criterion_of_level_bounds⟩ ⟨(h_loc_23921 R).1, rfl⟩
    refine AlgEquiv.ext fun x => ?_
    have hx := congrArg (fun Θ : R⸨X⸩ ≃ₐ[R] R⸨X⸩ => Θ (Φ₁ x)) h_loc_21866
    simpa [h_arg_9025] using hx
  have hyp := laurent_eq_shift_power_series y (-(a : ℤ)) hy.2
  set p := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with h_loc_5588
  have hp0 : PowerSeries.constantCoeff p = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, h_loc_5588, PowerSeries.coeff_mk]
    simpa using hy.1
  obtain ⟨r, hr, hr1⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries R)})
    (Polynomial.X ^ a - Polynomial.C p) (Polynomial.monic_X_pow_sub_C p ha.ne') 1
    (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      simp [hp0])
    (by
      apply IsUnit.map
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simpa [Polynomial.derivative_X_pow] using hunit)
  have hra : r ^ a = p := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hr
  have hr0 : PowerSeries.constantCoeff r = ((1 : Rˣ) : R) := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at hr1
    simpa [sub_eq_zero] using hr1
  set q := PowerSeries.invOfUnit r 1 with h_arg_1052
  have hrq : r * q = 1 := PowerSeries.mul_invOfUnit r 1 hr0
  set w := single (1 : ℤ) (1 : R) * ofPowerSeries ℤ R q with h_arg_5646
  have hw : w ^ a * y = 1 := by
    have hqp : ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p = 1 := by
      rw [← map_pow, ← map_mul, ← hra, ← mul_pow, mul_comm q r, hrq, one_pow, map_one]
    calc w ^ a * y
        = (single (1 : ℤ) (1 : R) ^ a * single (-(a : ℤ)) 1) *
            (ofPowerSeries ℤ R q ^ a * ofPowerSeries ℤ R p) := by
          rw [hyp, h_arg_5646, mul_pow]; ring
      _ = 1 := by rw [hsa, hqp, one_mul]
  have hw1 : w.coeff 1 = ((1 : Rˣ) : R) := by
    have h := coeff_single_mul_add (r := (1 : R)) (x := ofPowerSeries ℤ R q) (a := (0 : ℤ)) (b := 1)
    rw [zero_add] at h
    rw [h_arg_5646, h, one_mul, ← Nat.cast_zero, ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h_arg_1052, PowerSeries.constantCoeff_invOfUnit, inv_one]
  have h_loc_20890 : ∀ n < (1 : ℤ), w.coeff n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    rw [h_arg_5646, coeff_single_mul_add, coeff_of_power_series_of_neg _ (by omega), mul_zero]
  obtain ⟨Ψ, ⟨hΨ, h_loc_5081⟩, -⟩ := hex R 1 w hw1 h_loc_20890
  have hΦ : has_unit_multiplier 1 Ψ.symm := by
    have := (((h_loc_23921 R).2 1).2 Ψ hΨ).1
    rwa [inv_one] at this
  have h_loc_10489 : Ψ.symm y = single (-(a : ℤ)) 1 := by
    apply Ψ.injective
    rw [AlgEquiv.apply_symm_apply]
    have h₁ : Ψ (single (-(a : ℤ)) 1) * w ^ a = 1 := by
      rw [← h_loc_5081, ← map_pow, ← map_mul, mul_comm, hsa, map_one]
    calc y = y * (Ψ (single (-(a : ℤ)) 1) * w ^ a) := by rw [h₁, mul_one]
      _ = (w ^ a * y) * Ψ (single (-(a : ℤ)) 1) := by ring
      _ = Ψ (single (-(a : ℤ)) 1) := by rw [hw, one_mul]
  exact ⟨Ψ.symm, ⟨hΦ, h_loc_10489⟩, fun Φ₂ ⟨h₂, h_arg_14092⟩ => uniq _ _ hΦ h_loc_10489 h₂ h_arg_14092⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
