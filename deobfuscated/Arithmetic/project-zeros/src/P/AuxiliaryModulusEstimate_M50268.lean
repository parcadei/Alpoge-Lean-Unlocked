module

public import P.RationalBoxApproximation_M51188
public import P.SeparatedScaleBounds_M23067
public import P.EntropyLeLogCardOfLoc_M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

theorem auxiliary_modulus_estimate {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)]
    (ha : e.AuxiliarySizeBounds a q) (polynomial_differentiation : a ≤ 2) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) {t : ℝ≥0}
    {R' : ℕ} {y : Inv_100 w (Box q)} {R₁ D₁ h_arg_6607 z S S₁ hle_112 : ℝ} (hr : FiniteIndexData.SeparatedScaleBounds S S₁ hle_112)
    (hqa : ∀ α, Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) (hz : 1 ≤ z) (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hσ1 : 1 ≤ Fintype.card σ)
    (hR : R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁) (hD : D₁ + 10 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9)
    (h : cartier_image_condition (has_100 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => e.int_100 (ν v) y) R₁ D₁ h_arg_6607) :
    cartier_image_condition (e.inv_100 hν wi t R' ha y) (R₁ + 300 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
      (D₁ + 10 * S₁ ^ 6 * Real.log S) (h_arg_6607 + 20 * hle_112) := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.power_lower_bound
  have h_loc_20382 : 0 < S₁ := lt_of_lt_of_le (by norm_num) hS₁
  have h_le_6691 : 1 ≤ S₁ * hle_112 := by
    have := hr.inv_scale_le
    rw [div_le_iff₀ h_loc_20382] at this
    linarith
  have prime_bound_le : 0 < hle_112 := by
    by_contra hc
    push_neg at hc
    nlinarith
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  have h_le_6312 : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le h_loc_20382]
    linarith [Real.exp_one_lt_d9]
  set sg := Real.sqrt (Fintype.card σ * z) with hsg
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have h_loc_18622 : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
  have hsq : sg ^ 2 = (Fintype.card σ : ℝ) * z := Real.sq_sqrt (by linarith)
  have h_le_8156 : 1 ≤ sg := Real.one_le_sqrt.mpr h_loc_18622
  have h_le_6147 : sg ≤ S₁ := by nlinarith
  have exh_100 : Real.log (sg / hle_112) ≤ 2 * Real.log S₁ := by
    have h1 : sg / hle_112 ≤ S₁ * S₁ := by
      rw [div_le_iff₀ prime_bound_le]
      nlinarith
    calc Real.log (sg / hle_112) ≤ Real.log (S₁ * S₁) :=
          Real.log_le_log (div_pos (by linarith) prime_bound_le) h1
      _ = 2 * Real.log S₁ := by rw [Real.log_mul h_loc_20382.ne' h_loc_20382.ne']; ring
  have hg : 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / hle_112)) + 1 ≤ 60 * sg * Real.log S₁ + 1 := by
    rw [NNReal.coe_one, mul_one]
    nlinarith
  have exists_bounded_automorphy_factor_1 : 1 ≤ sg * Real.log S₁ := by nlinarith
  have hcard : Real.log (Fintype.card (Box (e.skew_adjoint_of_hermitian_contraction a q))) ≤ sg ^ 2 := by
    rw [hsq, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_prod fun α _ => by exact_mod_cast (NeZero.ne (e.skew_adjoint_of_hermitian_contraction a q α))]
    calc ∑ α, Real.log (e.skew_adjoint_of_hermitian_contraction a q α : ℝ) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqa α
      _ = (Fintype.card σ : ℝ) * z := by simp [Finset.sum_const, Finset.card_univ]
  have h_loc_576 : ∀ {Φ : Type} [Fintype Φ] (φ : Box (e.skew_adjoint_of_hermitian_contraction a q) → Φ) (X : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a q)), siegel_uniformization_1 X →
      H (fun o => φ (X o)) ≤ sg ^ 2 := fun φ X hX =>
    (Ari_102.PrimeLocalAnalysis.entropy_le_of_observable hX.1 fun ω ω' h => by rw [h]).trans
      ((com_125.entropy_le_log_card_of_loc hX.1).trans hcard)
  have hρ : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by rw [NNReal.coe_one]; linarith
  set g := 20 * ((1 : ℝ≥0) : ℝ) * sg * (1 + Real.log (sg / hle_112)) + 1 with h_arg_11927
  have h_le_7561 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have h1 := cartier_image_reindex (e.extended_padic_condition ha wi) h
  have h2 := entropy_bound_of_separated_scales hr 1 hρ (e.box_place_color a wi) h_le_8156 h_le_6147 (h_loc_576 _) (by linarith) (by linarith) h1
  have h3 := entropy_bound_of_separated_scales hr 1 hρ e.transform_box h_le_8156 h_le_6147 (h_loc_576 _) (by linarith) (by linarith) h2
  have h4 := entropy_bound_of_separated_scales hr 1 hρ e.restrict_series_degree h_le_8156 h_le_6147 (h_loc_576 _) (by linarith) (by linarith) h3
  have h5 := invariant_family_error_bound hr 1 hρ h_le_8156 h_le_6147 hcard (by linarith) (by linarith) (by linarith) h4
  refine cartier_image_condition_mono h5 (by linarith) (by linarith) ?_
  rw [NNReal.coe_one]
  linarith

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
