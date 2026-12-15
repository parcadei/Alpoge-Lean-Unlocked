import P.Bounded_M82706

noncomputable section
namespace w_arith.ValuedFieldExtensions_5.SchemeSetting_1
open NumberField

namespace dedekind_arithmetic_condition_holds_2

set_option linter.unusedSectionVars false

variable {E : Type} [Field E] [NumberField E]

theorem mem_place_ideal_iff (v : FinitePlace E) (a : E) : a ∈ exists_ball_differentiable_scaled_chart v ↔ v a ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  rfl

theorem finite_place_value_ne_top (v : FinitePlace E) : exists_ball_differentiable_scaled_chart v ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have h1 : v (algebraMap (𝓞 E) E x) < 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_lt_one_iff_mem (K := E) (v := v.maximalIdeal) x).mpr hx
  have eva_108 : algebraMap (𝓞 E) E x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hx0
  have h2 : (algebraMap (𝓞 E) E x)⁻¹ ∈ exists_ball_differentiable_scaled_chart v := by rw [h]; trivial
  rw [mem_place_ideal_iff, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.mpr eva_108)] at h2
  exact absurd h1 (not_lt.mpr h2)

theorem is_integral_div_pow_of_chart (O : ValuationSubring E) (x : 𝓞 E) : (x : E) ∈ O := by
  have wed_100 := Valuation.valuationSubring.integers (v := O.valuation)
  have hi : IsIntegral O.valuation.valuationSubring (x : E) :=
    (RingOfIntegers.isIntegral_coe x).tower_top
  exact O.mem_of_valuation_le_one _ (wed_100.mem_of_integral hi)

theorem inv_mem_of_residue_ne_zero (O : ValuationSubring E) (y : O) (hy : y ∉ IsLocalRing.maximalIdeal O) :
    (y : E)⁻¹ ∈ O := by
  have hu : IsUnit y := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hy
  have h1 : O.valuation (y : E) = 1 := (O.valuation_eq_one_iff y).mp hu
  apply O.mem_of_valuation_le_one
  rw [map_inv₀, h1, inv_one]

theorem exists_ball_eval_ne_zero (O : ValuationSubring E) (hO : O ≠ ⊤) : ∃ v : FinitePlace E, exists_ball_differentiable_scaled_chart v = O := by
  let f : 𝓞 E →+* O := (algebraMap (𝓞 E) E).codRestrict O (fun x => is_integral_div_pow_of_chart O x)
  let P' : Ideal (𝓞 E) := Ideal.comap f (IsLocalRing.maximalIdeal O)
  have hP' : P' ≠ ⊥ := by
    intro hbot
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have admissible_forms_criterion : f b ∉ IsLocalRing.maximalIdeal O := by
      intro hm
      have h_le_4639 : b ∈ P' := hm
      rw [hbot] at h_le_4639
      exact analytic_polynomial_condition_of_special_linear ((Submodule.mem_bot _).mp h_le_4639)
    rw [div_eq_mul_inv]
    exact O.mul_mem _ _ (is_integral_div_pow_of_chart O a) (inv_mem_of_residue_ne_zero O (f b) admissible_forms_criterion)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 E) := ⟨P', inferInstance, hP'⟩
  refine ⟨FinitePlace.mk P, ?_⟩
  have hball : exists_ball_differentiable_scaled_chart (FinitePlace.mk P) = (P.valuation E).valuationSubring := by
    simp only [exists_ball_differentiable_scaled_chart, FinitePlace.maximalIdeal_mk]
  rw [hball, ← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hO
  intro y hy
  rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at hy
  obtain ⟨n, d, hnd⟩ :=
    IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer P y hy
  have hd : f d ∉ IsLocalRing.maximalIdeal O := d.2
  have has_matrix_derivative_at_ratio : (d : 𝓞 E) ≠ 0 := fun h => d.2 (h ▸ P.asIdeal.zero_mem)
  have eva_108 : algebraMap (𝓞 E) E d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr has_matrix_derivative_at_ratio
  have hy' : y = algebraMap (𝓞 E) E n * (algebraMap (𝓞 E) E d)⁻¹ := by
    rw [← hnd, mul_inv_cancel_right₀ eva_108]
  rw [hy']
  exact O.mul_mem _ _ (is_integral_div_pow_of_chart O n) (inv_mem_of_residue_ne_zero O (f d) hd)

end dedekind_arithmetic_condition_holds_2

theorem dedekind_arithmetic_condition_holds_2 : dedekind_arithmetic_condition_78 := fun _ _ _ =>
  ⟨dedekind_arithmetic_condition_holds_2.mem_place_ideal_iff, fun O => ⟨dedekind_arithmetic_condition_holds_2.exists_ball_eval_ne_zero O, fun ⟨v, wed_100⟩ => wed_100 ▸ dedekind_arithmetic_condition_holds_2.finite_place_value_ne_top v⟩⟩

end w_arith.ValuedFieldExtensions_5.SchemeSetting_1
