import P.IterateUpperBound_M49271
import P.SumSmulDerivationApply_M75530

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open AbcStatement_1 MvPolynomial w_arith.V

theorem polynomial_arithmetic_condition_holds : faltings_coset_height_reduction := by
  intro hD hE G hV g P T m k N f 𝒞 p q hP h𝒞 hp hq F _ _ y hy
  obtain ⟨b, hbt, hb⟩ := w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bound_4.exists_dual_derivation_basis_2 hD hE
    (w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bound_4.is_transcendence_basis_of_independent P T hP)
  have hδ := w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bound_4.derivation_complement_of_bracket P.aev_100 b hbt
  set δ := (Matrix.of fun l j => P.aev_100 j ((P.x ∘ T) l)).det
  let P' : Pair := { P with aev_100 := b }
  have h_loc_2086 : ∀ u, P.der_117 u = P'.der_117 u * δ := fun u =>
    w_arith.V.EffectiveForm_1.GeometricAuxiliaryHypotheses.bombieri_lang_height_bound_4.log_derivative_det_eq P.aev_100 b hb u
  let 𝒞' : AffineRatioCover.SeparatingFormFamily P' m k fun i => f i / δ ^ m :=
    { compact_product_measure_estimate := 𝒞.compact_product_measure_estimate, valuation_monomial_lt_comparison := 𝒞.valuation_monomial_lt_comparison, exists_chart_for_parameter_fiber := 𝒞.exists_chart_for_parameter_fiber, s := 𝒞.s, r := 𝒞.r, den := 𝒞.den,
      den_pos := 𝒞.den_pos, partition := 𝒞.partition, c := 𝒞.c, u := 𝒞.u, unit := 𝒞.unit,
      expand := fun t i => by
        have h := 𝒞.expand t i
        simp only [h_loc_2086, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        change AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) = _
        rw [show AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / δ ^ m / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) =
          AffineRatioCover.generic_point_compatibility P (𝒞.exists_chart_for_parameter_fiber t) (𝒞.s t) * (f i / P.x (𝒞.exists_chart_for_parameter_fiber t) ^ k) / δ ^ m by ring, h, Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, mul_div_assoc, div_self (pow_ne_zero _ hδ), mul_one]
        rfl }
  refine hV g P' T m k N _ 𝒞' p (q * δ ^ m) (fun i j => ?_) hP h𝒞 hp (fun i => ?_) F y hy
  · change b j (P.x (T i)) = _
    rw [show P.x (T i) = (P.x ∘ T) i from rfl, hbt]
    exact if_congr eq_comm rfl rfl
  · change q * δ ^ m * (f i / δ ^ m) = aeval P.x (p i)
    rw [← hq i]
    field_simp

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
