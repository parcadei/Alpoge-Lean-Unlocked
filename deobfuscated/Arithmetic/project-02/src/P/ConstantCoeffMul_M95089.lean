import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PowerSeriesSubalgebra

variable {R : Type} [CommRing R]

def laurent_series_subalgebra (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [Genus_1.algebra_map_eq_single_zero_3, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem mem_subalgebra_iff_negative_coeff_zero {y : R⸨X⸩} : y ∈ laurent_series_subalgebra R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma coeff_zero_coe_power_series (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma exists_power_series_of_mem_laurent {y : R⸨X⸩} (hy : y ∈ laurent_series_subalgebra R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem constant_coeff_mul {x y : R⸨X⸩} (hx : x ∈ laurent_series_subalgebra R) (hy : y ∈ laurent_series_subalgebra R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := exists_power_series_of_mem_laurent hx
  obtain ⟨q, rfl⟩ := exists_power_series_of_mem_laurent hy
  rw [← PowerSeries.coe_mul, coeff_zero_coe_power_series, coeff_zero_coe_power_series, coeff_zero_coe_power_series, map_mul]

private lemma aeval_power_series_coe {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma exists_power_series_lift_3 {σ : Type} {v : σ → R⸨X⸩} (wed_100 : ∀ i, v i ∈ laurent_series_subalgebra R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => exists_power_series_of_mem_laurent (wed_100 i)
  exact ⟨p, funext hp⟩

theorem aeval_mem_laurent_subalgebra {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (wed_100 : ∀ i, v i ∈ laurent_series_subalgebra R) : aeval v P ∈ laurent_series_subalgebra R := by
  obtain ⟨p, rfl⟩ := exists_power_series_lift_3 wed_100
  rw [aeval_power_series_coe]
  exact ⟨_, rfl⟩

theorem constant_coeff_aeval_4 {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (wed_100 : ∀ i, v i ∈ laurent_series_subalgebra R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := exists_power_series_lift_3 wed_100
  simp only [aeval_power_series_coe, coeff_zero_coe_power_series]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem exists_laurent_inverse_of_unit_coeff {y : R⸨X⸩} (hy : y ∈ laurent_series_subalgebra R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ laurent_series_subalgebra R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := exists_power_series_of_mem_laurent hy
  rw [coeff_zero_coe_power_series] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.PowerSeriesSubalgebra
