module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.ValuationGroupConditionHolds_M98676

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped NNReal
open w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition

namespace local_section_derivative_bound

variable {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0)

def pow_dvd_of_mem_sup_span (P : MvPolynomial (Fin g) E) : ℝ≥0 := P.support.sup fun d => u (P.coeff d)

theorem coeff_le_polynomial_norm (P : MvPolynomial (Fin g) E) (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ pow_dvd_of_mem_sup_span u P := by
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem power_series_valuation_estimate (P : MvPolynomial (Fin g) E) :
    power_series_valuation_bound_1 u (P : MvPowerSeries (Fin g) E) (pow_dvd_of_mem_sup_span u P) := by
  refine ⟨fun β => by rw [MvPolynomial.coeff_coe]; exact coeff_le_polynomial_norm u P β, ?_⟩
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup P.support hP fun d => u (P.coeff d)
    exact ⟨d, by rw [MvPolynomial.coeff_coe]; exact hd.symm⟩
  · have h0 : P = 0 := MvPolynomial.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hP)
    subst h0
    exact ⟨0, by simp [pow_dvd_of_mem_sup_span]⟩

theorem power_series_valuation_bound_unique {G : MvPowerSeries (Fin g) E} {a b : ℝ≥0} (ha : power_series_valuation_bound_1 u G a)
    (hb : power_series_valuation_bound_1 u G b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  refine le_antisymm ?_ ?_
  · rw [← hα]
    exact hb.1 α
  · rw [← hβ]
    exact ha.1 β

theorem coefficient_valuation_sup_mul (P Q : MvPolynomial (Fin g) E) : pow_dvd_of_mem_sup_span u (P * Q) = pow_dvd_of_mem_sup_span u P * pow_dvd_of_mem_sup_span u Q := by
  have h1 := power_series_valuation_estimate u (P * Q)
  rw [MvPolynomial.coe_mul] at h1
  exact power_series_valuation_bound_unique u h1 (valuation_group_condition_holds E ℝ≥0 g u _ _ _ _ (power_series_valuation_estimate u P) (power_series_valuation_estimate u Q))

theorem polynomial_valuation_add_le_max (P Q : MvPolynomial (Fin g) E) : pow_dvd_of_mem_sup_span u (P + Q) ≤ max (pow_dvd_of_mem_sup_span u P) (pow_dvd_of_mem_sup_span u Q) :=
  Finset.sup_le fun d _ => by
    rw [MvPolynomial.coeff_add]
    exact (u.map_add _ _).trans (max_le_max (coeff_le_polynomial_norm u P d) (coeff_le_polynomial_norm u Q d))

theorem eq_zero_of_polynomial_valuation_eq_zero {P : MvPolynomial (Fin g) E} (h : pow_dvd_of_mem_sup_span u P = 0) : P = 0 :=
  MvPolynomial.ext _ _ fun d => by
    rw [MvPolynomial.coeff_zero]
    have hd := coeff_le_polynomial_norm u P d
    rw [h] at hd
    exact u.zero_iff.1 (nonpos_iff_eq_zero.1 hd)

def valuation_of_character_scale : Valuation (MvPolynomial (Fin g) E) ℝ≥0 where
  toFun := pow_dvd_of_mem_sup_span u
  map_zero' := by simp [pow_dvd_of_mem_sup_span]
  map_one' := by
    classical
    rw [pow_dvd_of_mem_sup_span, ← MvPolynomial.C_1, MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg one_ne_zero,
      Finset.sup_singleton, MvPolynomial.coeff_monomial, if_pos rfl, map_one]
  map_mul' := coefficient_valuation_sup_mul u
  map_add_le_max' := polynomial_valuation_add_le_max u

end local_section_derivative_bound

open local_section_derivative_bound in
public theorem valuation_boundedness : analytic_derivative_bound_condition := by
  intro E F _ _ _ g T u hT hadj
  let v₀ : Valuation (MvPolynomial (Fin g) E) ℝ≥0 := valuation_of_character_scale u
  have hS : nonZeroDivisors (MvPolynomial (Fin g) E) ≤ v₀.supp.primeCompl := fun x hx => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
    exact fun h0 => nonZeroDivisors.ne_zero hx (eq_zero_of_polynomial_valuation_eq_zero u h0)
  let v₁ := v₀.extendToLocalization hS (FractionRing (MvPolynomial (Fin g) E))
  let φ : F ≃ₐ[E] FractionRing (MvPolynomial (Fin g) E) :=
    (hT.aevalEquivField.trans ((IntermediateField.equivOfEq hadj).trans IntermediateField.topEquiv)).symm
  refine ⟨v₁.comap (φ : F →+* FractionRing (MvPolynomial (Fin g) E)), fun P => ?_⟩
  have hφ : φ (MvPolynomial.aeval T P) = algebraMap _ _ P := by
    apply φ.symm.injective
    rw [AlgEquiv.symm_apply_apply]
    simp [φ, hT.aevalEquivField_algebraMap_apply_coe]
  show v₁ (φ (MvPolynomial.aeval T P)) = _
  rw [hφ, Valuation.extendToLocalization_apply_map_apply]
  rfl

end w_arith.AbelianHeights_1.Dual
