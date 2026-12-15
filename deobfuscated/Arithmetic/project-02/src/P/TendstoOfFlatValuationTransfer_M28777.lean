import P.ContainsSpecialLinear_M70313
import P.CommuteOrBoundedCommonMultiple_M03498
import P.FgAdjoinAndIsTranscendenceBasis_M69477

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData

open Module IntermediateFieldIndependence_2 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace coefficient_field_condition

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}

theorem finrank_add_one_of_cyclic_ker (N : IterateUpperBound Ω x) (y : N.1) (hy : (y : K) = x) : finrank Ω⟮y⟯ N.1 = finrank Ω⟮x⟯ N.1 := by
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  have h := IntermediateField.adjoin_map Ω {y} (IsScalarTower.toAlgHom Ω N.1 K)
  rw [Set.image_singleton, show IsScalarTower.toAlgHom Ω N.1 K y = x from hy] at h
  exact Algebra.finrank_eq_of_equiv_equiv ((Ω⟮y⟯.equivMap _).trans (equivOfEq h)).toRingEquiv (.refl _)
    (RingHom.ext fun _ => rfl)

theorem tendsto_of_flat_valuation_transfer (hC : Bou_101) (hA : ValuationNormMeanHypotheses) (h_loc_16413 : field_extension_parameter_condition) (hx : TrivialPolynomialReduction Ω x) {B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ}
    (hB : SymmetricIntersectionLaws L t x B) {S : Finset K} (hS : polynomial_family_relation S) :
    Inter.weighted_extension_bound (fun p : AbsoluteValueExtensionPoint Ω x => eta_100 (S.sup p.1)) (-B (exi_113 K t) (is_algebraic_of_mem_adjoin_1 K S)) := by
  have := hx.closed
  have hm := hA.mean Ω K x hx
  obtain ⟨N, -, hN, -⟩ := hm.level IterateUpperBound.box_parametrization_bot S
  obtain ⟨hc, π, -, -, p1, p2, -⟩ := hm.exists_finsupp_finite_place_exponents N
  have : IsScalarTower Ω N.1 K := .of_algebraMap_eq fun _ => rfl
  obtain ⟨S', rfl⟩ : ∃ S' : Finset N.1, S'.image (↑) = S :=
    ⟨S.preimage (↑) Subtype.val_injective.injOn, by
      rw [Finset.image_preimage, Finset.filter_true_of_mem fun a ha => ⟨⟨a, hN a ha⟩, rfl⟩]⟩
  have hS' : polynomial_family_relation S' := by
    obtain ⟨_, h, h0⟩ := hS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
    exact ⟨s, hs, fun h => h0 (by simp [h])⟩
  have e := (hB.has_100 N.1 ⟨x, N.1.algebraMap_mem (AdjoinSimple.gen Ω x)⟩ rfl _ _ hS'.eval_ne_zero_iff_eventually).fibre
  rw [finrank_add_one_of_cyclic_ker N _ rfl] at e
  rw [ParameterIdentities.right hB (SamePowerClasses.polynomial_expression_bound_map_of_monomials (D' := is_algebraic_of_mem_adjoin_1 K S') fun V _ => by rw [valuation_sup_eq hS, valuation_sup_eq hS', Finset.sup_image]; rfl)]
  obtain ⟨s1, -, s2⟩ := (h_loc_16413 Ω N.1).1 S' hS'
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := p2 ((-exists_monic_division_degree_bound Ω S').mapRange Int.cast Int.cast_zero)
  have e1 : (fun p : AbsoluteValueExtensionPoint Ω x => eta_100 ((S'.image (↑)).sup p.1)) =
      fun p => (-exists_monic_division_degree_bound Ω S').mapRange Int.cast Int.cast_zero (π p) * p.exists_adjoin_coeffs_of_valuation_cover N := funext fun p => by
    obtain ⟨s, hs, h0, h⟩ := (s2 (π p)).2
    rw [Finsupp.mapRange_apply, Finsupp.neg_apply, ← h, ← p1]
    refine congrArg eta_100 (le_antisymm (Finset.sup_le fun a ha => ?_) (Finset.le_sup (Finset.mem_image_of_mem _ hs)))
    obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 ha
    rcases eq_or_ne a 0 with rfl | h1
    · simp
    rw [← multiplier_le_iff (by simpa using h0) (by simpa using h1), p1, p1, h]
    exact mul_le_mul_of_nonneg_right (Int.cast_le.2 (((π p).filtration_iff_le_valuation h1).1 ((hC.algebraic_extension_condition_1 Ω _ _ _).1 (s1 a ha') _)))
      (hm.eventually_norm_sub_fderiv_le_second_variable N p).1.le
  have := N.2
  have hp : (finrank Ω⟮x⟯ N.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  refine ⟨e1 ▸ bracket_quadratic_form_le, ?_⟩
  rw [e1, definable_formula_exists_arrays, Finsupp.sum_mapRange_index (by simp), div_eq_iff hp, neg_mul, mul_comm, is_algebraic_of_mem_adjoin_1, e, ← Int.cast_neg,
    ← CartierDivisor.neg_label_value, CartierDivisor.finrank_adjoin_le_card_of_galois_labels, Finsupp.sum, Finsupp.sum, Int.cast_sum]
  rfl

theorem top [IsAlgClosed K] (v : Valuation K ℝ≥0) {S : Finset K} (hS : polynomial_family_relation S) :
    ∃ s, s ≠ 0 ∧ v s = S.sup v ∧ v.valuationSubring.valuation s = hom_100 (is_algebraic_of_mem_adjoin_1 K S) v.valuationSubring := by
  obtain ⟨s, hs, e⟩ := exists_valuation_maximizer (K := K) hS v.valuationSubring
  exact ⟨s, fun h => vanishing_bound_ne_zero (is_algebraic_of_mem_adjoin_1 K S) v.valuationSubring (by simp [← e, h]),
    le_antisymm (Finset.le_sup hs) (Finset.sup_le fun a ha =>
    (v.isEquiv_valuation_valuationSubring a s).2 ((matrix_lift_vanishing_bound hS _ ha).trans_eq e.symm)), e⟩

end coefficient_field_condition

theorem intermediate_field_polynomial_reduction_4 : intermediate_polynomial_evaluation := by
  intro ⟨hC, hA⟩ h_loc_16413 hSp L Ω K _ _ _ _ _ t x ht hx B hB D l hl
  have := hx.closed
  obtain ⟨S, T, hS, hT, e⟩ := hSp L Ω K t x ht hx D
  have h := ((coefficient_field_condition.tendsto_of_flat_valuation_transfer hC hA h_loc_16413 hx hB hS).fg_adjoin_and_is_transcendence_basis (hA.mean Ω K x hx) (coefficient_field_condition.tendsto_of_flat_valuation_transfer hC hA h_loc_16413 hx hB hT)).2
  rw [ParameterIdentities.right hB e.polynomial_expression_bound_map_of_monomials, map_sub, show (fun p => eta_100 (l p)) = _ from funext fun p => ?_, h]
  · ring
  obtain ⟨s, a0, a1, a2⟩ := coefficient_field_condition.top p.1 hS
  obtain ⟨s', exi_122, evr_100, blm_100⟩ := coefficient_field_condition.top p.1 hT
  rw [← hl p (s / s') (by rw [e _ fun c => p.valuation_algebra_map_le_one _, vanishing_bound_sub, map_div₀, a2, blm_100]), ← a1, ← evr_100]
  exact (Inter.is_real_valuation_of_nnreal p.1).hol_100 a0 exi_122

end w_arith.ValuedFieldExtensions_5.SaturatedSiegelFamilyData
