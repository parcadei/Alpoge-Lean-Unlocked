module
public import P.BoundedIntegralPolynomialData_M73293

@[expose] public section

namespace Corollaries_1

open NumberField IsDedekindDomain Module

private theorem prod_abs_norm_dvd_pow {F : Type} [Field F] [NumberField F] (n : ℤ)
    (s : Finset (HeightOneSpectrum (𝓞 F)))
    (hs : ∀ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)}) :
    ∏ v ∈ s, Ideal.absNorm v.asIdeal ∣ n.natAbs ^ finrank ℚ F := by
  have hdvd : ∏ v ∈ s, v.asIdeal ∣ Ideal.span {(n : 𝓞 F)} := by
    refine Finset.prod_dvd_of_coprime (fun v _ w _ hvw => ?_) hs
    exact Ideal.isCoprime_iff_sup_eq.mpr
      (v.isMaximal.coprime_of_ne w.isMaximal fun h => hvw (HeightOneSpectrum.ext h))
  have h := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  rwa [map_prod, Ideal.absNorm_span_singleton, ← map_intCast (algebraMap ℤ (𝓞 F)),
    Algebra.norm_algebraMap, RingOfIntegers.rank, Int.natAbs_pow] at h

theorem number_field_log_estimate_15 : int_cast_height_weight_le_log_abs := by
  intro F _ _ n hn
  have hlo_136 : Ideal.span {(n : 𝓞 F)} ≠ 0 := by simpa using hn
  have hfin := Ideal.finite_factors hlo_136
  have h_loc_4613 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1} =
      {v | v.asIdeal ∣ Ideal.span {(n : 𝓞 F)}} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← HeightOneSpectrum.valuation_lt_one_iff_dvd (K := F),
      map_intCast]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have eva_108 : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v =>
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (n : F) < 1},
    Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ _
  rw [h_loc_4613, finsum_mem_eq_finite_toFinset_sum _ hfin, div_le_iff₀' hd,
    ← Real.log_prod fun v _ => eva_108 v, ← Real.log_pow]
  refine Real.log_le_log (Finset.prod_pos fun v _ => (eva_108 v).symm.lt_of_le (Nat.cast_nonneg _)) ?_
  have h := Nat.le_of_dvd (by positivity) (prod_abs_norm_dvd_pow n hfin.toFinset
    fun v wed_100 => hfin.mem_toFinset.mp wed_100)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_prod, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at h
  exact h

end Corollaries_1
