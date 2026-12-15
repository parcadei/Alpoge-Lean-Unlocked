import P.LaurentDerivativeCoeff_M92195
import P.LaurentSeriesSmulEqMul_M17460

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries
open HahnSeries (single)

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.LaurentEvaluation
open Genus_1

variable {R : Type} [CommRing R]

private lemma laurent_derivative_coeff (f : R⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative R f).coeff n = ((n + 1 : ℤ) : R) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]

private lemma negative_coeff_mul_eq_zero {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : ∀ m < 0, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun weighted_polynomial_degree hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : weighted_polynomial_degree.1 < 0
  · rw [hx _ h, zero_mul]
  · rw [hy weighted_polynomial_degree.2 (by omega), mul_zero]

private lemma coeff_zero_mul_of_nonnegative {x y : R⸨X⸩} (hx : ∀ m < 0, x.coeff m = 0)
    (hy : ∀ m < 0, y.coeff m = 0) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single ((0 : ℤ), (0 : ℤ))]
  · intro weighted_polynomial_degree hij eva_108
    rw [Finset.mem_antidiagonal] at hij
    by_cases h : weighted_polynomial_degree.1 < 0
    · rw [hx _ h, zero_mul]
    · by_cases h' : weighted_polynomial_degree.2 < 0
      · rw [hy _ h', mul_zero]
      · exact absurd (Prod.ext (by omega) (by omega)) eva_108
  · intro h
    by_cases hx0 : x.coeff 0 = 0
    · rw [hx0, zero_mul]
    by_cases hy0 : y.coeff 0 = 0
    · rw [hy0, mul_zero]
    exact absurd (Finset.mem_antidiagonal.mpr (by simp [hx0, hy0])) h

private def map_cell_measure {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := by
    ext n
    rw [HahnSeries.map_coeff]
    by_cases hn : n = 0 <;> simp [hn, HahnSeries.coeff_one]
  map_mul' x y := by
    have e : ∀ z : R⸨X⸩, z.map φ = z.map (φ : R →ₙ+* R') := fun z => by ext; rfl
    rw [e (x * y), e x, e y]
    exact HahnSeries.map_mul _
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private lemma map_series_coeff {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (map_cell_measure φ y).coeff n = φ (y.coeff n) := rfl

private lemma laurent_map_eq_coeff_map {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    y.map φ = map_cell_measure φ y := rfl

private lemma derivative_map_laurent {R' : Type} [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    LaurentSeries.derivative R' (map_cell_measure φ y) = map_cell_measure φ (LaurentSeries.derivative R y) := by
  ext n
  rw [laurent_derivative_coeff, map_series_coeff, map_series_coeff, laurent_derivative_coeff, map_mul, map_intCast]

private lemma aeval_map_cell_measure {R' : Type} [CommRing R'] (φ : R →+* R') {σ : Type}
    (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    aeval (fun i => map_cell_measure φ (v i)) (map φ P) = map_cell_measure φ (aeval v P) := by
  rw [aeval_def, aeval_def, eval₂_map, eval₂_comp_left]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, map_series_coeff, Genus_1.algebra_map_eq_single_zero_3,
    Genus_1.algebra_map_eq_single_zero_3, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem etale_chart_series_map {G : CommonFormallyEtaleHypersurfaceChart R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩} (h : etale_chart_series_condition G x X ρ)
    (R' : Type) [CommRing R'] (φ : R →+* R') :
    etale_chart_series_condition (map φ G) (φ ∘ x) (fun i => (X i).map φ) (ρ.map φ) := by
  obtain ⟨h0, hc, hρ, hu, h_loc_4251⟩ := h
  have e : ∀ y : R⸨X⸩, y.map φ = map_cell_measure φ y := laurent_map_eq_coeff_map φ
  refine ⟨?_, fun i => ⟨by simp [(hc i).1], fun n hn => by simp [(hc i).2 n hn]⟩,
    fun n hn => by simp [hρ n hn], by simpa using hu.map φ, ?_⟩
  · simp only [e]
    rw [aeval_map_cell_measure, h0, map_zero]
  · have hg : ∀ j, prime_factors_at_chart (map φ G) (fun i => map_cell_measure φ (X i)) j = map_cell_measure φ (prime_factors_at_chart G X j) := by
      intro j
      simp only [prime_factors_at_chart, pderiv_map]
      exact aeval_map_cell_measure φ X _
    have hd : ∀ i, LaurentSeries.derivative R' (map_cell_measure φ (X i)) =
        map_cell_measure φ (LaurentSeries.derivative R (X i)) := fun i => derivative_map_laurent φ (X i)
    simp only [e]
    funext j
    have hj := congrArg (map_cell_measure φ) (congrFun h_loc_4251 j)
    fin_cases j <;> simpa [cross_apply, hg, hd, map_sub, map_mul] using hj

private lemma algebra_hom_aeval {σ : Type} (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (v : σ → R⸨X⸩) (P : MvPolynomial σ R) :
    Φ (aeval v P) = aeval (fun i => Φ (v i)) P := by
  rw [aeval_def, aeval_def, ← AlgHom.coe_toRingHom, eval₂_comp_left]
  congr 1
  ext r
  simp

theorem exists_etale_series_lift {G : CommonFormallyEtaleHypersurfaceChart R} {x : Fin 3 → R} {X : Fin 3 → R⸨X⸩} {ρ : R⸨X⸩}
    (h : etale_chart_series_condition G x X ρ) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ) :
    (exists_lift_of_reduction X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = exists_lift_of_reduction (Φ ∘ X) ∧
      ∃ ρ', etale_chart_series_condition G x (Φ ∘ X) ρ' ∧ ρ'.coeff 0 = μ * ρ.coeff 0 := by
  obtain ⟨h0, hc, hρ, hu, h_loc_4251⟩ := h
  have h_loc_3015 : ∀ y : R⸨X⸩, (∀ m < 0, y.coeff m = 0) →
      (∀ m < 0, (Φ y).coeff m = 0) ∧ (Φ y).coeff 0 = y.coeff 0 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hΦ 0 y hy
    exact ⟨h1, by rw [h2]; simp⟩
  refine ⟨PolynomialReduction_7.map_reduction_lift X Φ fun i => (h_loc_3015 _ (hc i).2).2, ?_⟩
  set t := Φ (single 1 1) with ht
  have mem_base_of_mem_dvr_localizations := hΦ 1 (single 1 1) (fun m hm => by rw [HahnSeries.coeff_single_of_ne (by omega)])
  have hdt : ∀ m < 0, (LaurentSeries.derivative R t).coeff m = 0 := fun m hm => by
    rw [laurent_derivative_coeff, mem_base_of_mem_dvr_localizations.1 (m + 1) (by omega), mul_zero]
  have h_loc_11289 : (LaurentSeries.derivative R t).coeff 0 = μ := by
    rw [laurent_derivative_coeff, zero_add, mem_base_of_mem_dvr_localizations.2]
    simp
  obtain ⟨h_le_5827, h_le_2977⟩ := h_loc_3015 ρ hρ
  have com_102 : (Φ ρ * LaurentSeries.derivative R t).coeff 0 = μ * ρ.coeff 0 := by
    rw [coeff_zero_mul_of_nonnegative h_le_5827 hdt, h_le_2977, h_loc_11289, mul_comm]
  have hg : ∀ j, prime_factors_at_chart G (Φ ∘ X) j = Φ (prime_factors_at_chart G X j) := fun j => by
    simp only [prime_factors_at_chart]
    exact (algebra_hom_aeval (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X _).symm
  have hd : ∀ i, LaurentSeries.derivative R (Φ (X i)) =
      Φ (LaurentSeries.derivative R (X i)) * LaurentSeries.derivative R t := fun i =>
    w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialSubstitution_18.laurent_derivative_chain_rule hΦ (X i)
  refine ⟨Φ ρ * LaurentSeries.derivative R t, ⟨?_, fun i => ⟨?_, ?_⟩,
    negative_coeff_mul_eq_zero h_le_5827 hdt, ?_, ?_⟩, com_102⟩
  · have := algebra_hom_aeval (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) X G
    rw [h0, map_zero] at this
    exact this.symm
  · exact (h_loc_3015 _ (hc i).2).2.trans (hc i).1
  · exact (h_loc_3015 _ (hc i).2).1
  · rw [com_102]
    exact μ.isUnit.mul hu
  · funext j
    have hj := congrArg Φ (congrFun h_loc_4251 j)
    fin_cases j <;>
    · simp only [cross_apply, Pi.smul_apply, smul_eq_mul, hg, hd, Function.comp_apply] at hj ⊢
      simp only [map_sub, map_mul, Fin.reduceFinMk, Matrix.cons_val, Fin.isValue] at hj ⊢
      linear_combination LaurentSeries.derivative R t * hj

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.LaurentEvaluation
