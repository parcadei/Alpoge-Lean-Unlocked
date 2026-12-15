module
public import P.FgAdjoinAndIsTranscendenceBasis_M84852

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.CotangentGenerators
open MvPolynomial w_arith.V.EffectiveForm_1

theorem constant_coeff_aeval_rat_mv_polynomial {ι T F : Type} [Field F] {x : ι → F} {w : ι → MvPowerSeries T F}
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l) (P : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

theorem Sized_1.power_series_estimate_of_sized {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    {J : MvPolynomial ι ℤ} (blo_104 : aeval x J ≠ 0) {N b : ℕ}
    {f : MvPowerSeries T F} (h : Sized_1 w J N b f) (hf : f ≠ 0)
    (hnew : ∀ P : MvPolynomial ι ℤ, Bounded_1 b P →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) P ≠ 0 →
        aeval x P ≠ 0) :
    MvPowerSeries.constantCoeff f ≠ 0 := by
  obtain ⟨A, hA, hfA⟩ := h
  have hj0 : MvPowerSeries.constantCoeff (aeval w J) = aeval x J := constant_coeff_aeval_rat_mv_polynomial hw0 J
  have hj : IsUnit (aeval w J) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hj0]
    exact blo_104.isUnit
  have h_lt_62 : aeval w A ≠ 0 := by
    rw [← hfA]
    exact fun h0 => hf ((hj.pow N).mul_left_eq_zero.mp h0)
  have hfr : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A ≠ 0 := by
    have is_unit_of_matrix_base_change : aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) A =
        algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w A) := by
      rw [← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [is_unit_of_matrix_base_change]
    exact fun h0 => h_lt_62 (IsFractionRing.injective _ _ (h0.trans (map_zero _).symm))
  have hxA := hnew A hA hfr
  have hc := congrArg MvPowerSeries.constantCoeff hfA
  rw [map_mul, map_pow, hj0, constant_coeff_aeval_rat_mv_polynomial hw0] at hc
  intro h0
  rw [h0, zero_mul] at hc
  exact hxA hc.symm

theorem pderiv_mul_inv {σ F : Type} [Field F] {g : MvPowerSeries σ F}
    (hg : MvPowerSeries.constantCoeff g ≠ 0) (f : MvPowerSeries σ F) (t : σ) :
    g ^ 2 * MvPowerSeries.pderiv t (f * g⁻¹) =
      g * MvPowerSeries.pderiv t f - f * MvPowerSeries.pderiv t g := by
  have e : g * g⁻¹ = 1 := MvPowerSeries.mul_inv_cancel g hg
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_inv']
  linear_combination (g * MvPowerSeries.pderiv t f -
    f * MvPowerSeries.pderiv t g * (g * g⁻¹ + 1)) * e

end Corollaries_1.GeneratedCotangent_1.CotangentGenerators
