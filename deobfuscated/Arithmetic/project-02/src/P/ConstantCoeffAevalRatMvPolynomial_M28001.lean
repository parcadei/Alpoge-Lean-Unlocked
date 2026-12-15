import P.ModelLiftingPrinciples_M83199
import P.LaurentDerivativeCoeff_M92195
import P.EvalPartialAeval_M88815

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.has_ideal_factorization_1
open Genus_1

variable {R : Type} [CommRing R]

private lemma of_power_series_aeval {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, algebra_map_eq_single_zero_3, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma constant_coeff_aeval_rat_mv_polynomial {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma of_power_series_coeff_neg_1 (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma hahn_coeff_zero_of_power_series (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem exists_etale_chart_at_infinity (δ : ℕ) (G : CommonFormallyEtaleHypersurfaceChart R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (prime_factors_at_chart G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ etale_chart_series_condition G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have h_le_1258 : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have h_loc_14348 : prime_factors_at_chart G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [prime_factors_at_chart]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3.eval_partial_aeval, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      constant_coeff_aeval_rat_mv_polynomial, h_le_1258 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3.derivative_aeval_single_variable, DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3.eval_partial_aeval, PowerSeries.isUnit_iff_constantCoeff,
      constant_coeff_aeval_rat_mv_polynomial, h_le_1258 0 (map_zero _), ← h_loc_14348]
    exact hu
  obtain ⟨a, ha, ha0⟩ := DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3.exists_root_congr_of_derivative_unit _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialInterpolation_3.eval_partial_aeval] at ha
  set u := Function.update v 2 a with hu'
  have hcu := h_le_1258 a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constant_coeff_aeval_rat_mv_polynomial, hcu, ← h_loc_14348]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have h_loc_24386 : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← of_power_series_aeval, ha, map_zero]
  have h_le_6348 : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, of_power_series_aeval]
  have h_loc_7995 : w * aeval X (pderiv 2 G) = 1 := by
    rw [h_le_6348, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := DifferentialIntegration.number_field_absolute_value_comparison_2.PolynomialSubstitution_18.laurent_derivative_aeval X G
  simp only [hGX, map_zero, Fin.sum_univ_three, h_loc_24386, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have h_loc_7119 := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at h_loc_7119
  simp only [map_mul, aeval_X, h_loc_24386, hX1, one_mul] at h_loc_7119
  refine ⟨X, -w, h_loc_24386, hX1, hGX, fun i => ⟨?_, fun n hn => of_power_series_coeff_neg_1 _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [hahn_coeff_zero_of_power_series]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, of_power_series_coeff_neg_1 _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, hahn_coeff_zero_of_power_series]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, prime_factors_at_chart, h_loc_24386, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * h_loc_7995 + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * h_loc_7995 +
        w * h_loc_7119 + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * h_loc_7995

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.has_ideal_factorization_1
