import P.EquivariantPrimeFamilyBound_M33791

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace subfield_valuation_bound_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : FiniteFieldFamily L} [IsCurveFunctionField Ω F] {t : Ω}
  (k : NormalLevelSubgroup) (l : DiscriminantErrorHypotheses) (ht : TrivialPolynomialReduction L t) (X : Frame Ω F) {b : AbsoluteValueExtensionPoint L t} {M : AnalyticLocalSection Ω F S} (hM : LocalSectionSlopeCondition b.1 M)
include k l ht X hM

theorem height_of_prod_pow {J : Type} (A : Finset J) (G : J → S.monodromy_comparison_condition → F) (m : J → ℤ) (hG : ∀ j, CompatibleLocalFactors M (G j)) :
    CompatibleLocalFactors M (∏ j ∈ A, G j ^ m j) ∧ height_ratio_le M (∏ j ∈ A, G j ^ m j) = ∑ j ∈ A, m j • height_ratio_le M (G j) := by
  obtain ⟨m1, dot_product_singleton_words⟩ := l.mul L Ω F t ht X b S M hM
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨h1, h2, -⟩ := m1 1 one_ne_zero
    refine ⟨h1, h2.trans ?_⟩
    ext x
    simp [holomorphic_order_eq_valuation_exponent k.has_100.algebraic_relation one_ne_zero, x.neighborhood_condition_prod k.has_100.intermediate_field_polynomial_condition_holds_6]
  | insert j A hj ih =>
    obtain ⟨p1, p2, -⟩ := (dot_product_singleton_words _ (hG j)).1 (m j)
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -⟩ := (dot_product_singleton_words _ p1).2.1 _ ih.1
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact ⟨bracket_quadratic_form_le, by rw [definable_formula_exists_arrays, p2, ih.2]⟩

theorem siegel_family_invariance (hF : Inv_100) (hG : local_section_factor_and_value_formulas) {ι : Type} [Fintype ι] {s : ι → F} {Φ : Finset F} (hs : field_coordinate_relations Φ s)
    (hΦ : AuxiliarySizeBounds M Φ) (x : Place_1 Ω F) : lead b.1 x (local_section_value M s (M.sp x)) = eta_100 (exists_column_choice_for_det_product s x b.1) := by
  obtain ⟨g1, g2, -, -, polynomial_bound_of_joint_filtration⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have h1 := (l.one L Ω F t ht X b S M hM _ g1).1 x _ (M.over_specialization x)
  rw [g2, ((hF L Ω F t ht ι s hs.1).1 x).1, neg_inj] at h1
  rw [polynomial_bound_of_joint_filtration, lead, h1]

end subfield_valuation_bound_2

theorem field_matrix_comparison : intermediate_valuation_extension_1 := by
  intro k l hF hG hN hR L Ω F _ _ _ _ _ _ t ht ι _ s hs0 J _ κ _ s' m φ σ Φ E c hs hs' hσ hφ hE hd hc
  obtain ⟨X⟩ := k.linear_independent_of_local_matrix (Ω := Ω) (F := F)
  have hC := k.has_100
  suffices h : ∀ b : AbsoluteValueExtensionPoint L t, 0 ≤ E ∧ _ from ⟨(h (k.exists_weighted_extension ht).some).1, fun b => (h b).2⟩
  intro b
  obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
  obtain ⟨g1, g2, -, level_subgroup_of_matrix_and_polynomial, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have g' := fun j => hG L Ω F t ht X b S M hM (κ j) (s' j) Φ (hs' j) hΦ
  obtain ⟨p1, p2⟩ := subfield_valuation_bound_2.height_of_prod_pow k l ht X hM Finset.univ (fun j => local_section_value M (s' j)) m fun j => (g' j).1
  simp only [fun j => (g' j).2.1] at p2
  have hG' : ∀ β, (∏ j, local_section_value M (s' j) ^ m j) β = ∏ j, local_section_value M (s' j) β ^ m j := fun β => by simp
  generalize (∏ j, local_section_value M (s' j) ^ m j) = G' at p1 p2 hG'
  rw [← p2] at hE
  have hz : homogeneous_pullback_vanishing Ω s σ = hol_100 Ω σ + height_ratio_le M (local_section_value M s) := by rw [g2, homogeneous_pullback_vanishing]
  have hc0 : b.1 (c b) ≠ 0 := (map_ne_zero _).2 (hc b).1
  have hmem : (c b)⁻¹ • φ ∈ valuation_admissible_set M G' := fun β => by
    refine (((l.rings L Ω F t ht X b S M hM).2 β).2.2.1 _).2 fun V hV hO => ?_
    choose a ha using fun j => ((g' j).2.2.1 β).1
    have := (hc b).2 V hV a fun j => by
      rw [ha]
      exact ⟨(g' j).1.ne β, fun e => hO _ (((g' j).2.2.1 β).2 e)⟩
    simpa only [ha, hG'] using this
  obtain ⟨-, -, matrix_criterion_of_valuation_reduction, parameter_product_le_1, cubic_threshold_le, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := (parameter_product_le_1 _).1 hmem
  rw [cubic_threshold_le, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hc0), mul_one] at power_growth_estimate_of_le_pow
  refine ⟨fun x => ?_, ?_⟩
  · have := (hC.algebraic_extension_condition_1 Ω F _ _).1 ((Submodule.smul_mem_iff _ (inv_ne_zero (hc b).1)).1 n1) x
    rw [x.filtration_iff_le_valuation hφ] at this
    rw [hE, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation hφ, Finsupp.zero_apply]
    omega
  have e := hR L Ω F t ht X b S M hM G' _ φ σ p1 g1 hφ hσ.1 (hE ▸ hz ▸ hd)
  unfold product_expansion_of_local_factors at e
  rw [← hE, ← hz] at e
  have e1 : E.sum (fun x j => (j : ℝ) * (eta_100 (b.1 (x.val (σ / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le σ))) - eta_100 (exists_column_choice_for_det_product s x b.1))) =
      E.sum fun x j => j * eta_100 (b.1 (x.val (σ / local_section_value M s (M.sp x)))) := Finset.sum_congr rfl fun x hx => by
    have h0 := (hd x).resolve_left (Finsupp.mem_support_iff.1 hx)
    rw [hz, ← two_operator_vanishing_principle.valuation_exponent_eq_of_agree k l ht X hM g1 hσ.1 (M.over_specialization x)] at h0
    simp only
    rw [← lead_of_exponent_zero _ h0, (lead_is_real_valuation hC b.1 x).hol_100 hσ.1 (g1.ne _), subfield_valuation_bound_2.siegel_family_invariance k l ht X hM hF hG hs hΦ, lead]
  have e2 : (homogeneous_pullback_vanishing Ω s σ).sum (fun x j => (j : ℝ) * (eta_100 (b.1 (x.val (φ / x.exists_bounded_homogeneous_reduction ^ x.valuation_pow_degree_le_of_total_degree_le φ))) -
      ∑ j, m j * eta_100 (exists_column_choice_for_det_product (s' j) x b.1))) = (homogeneous_pullback_vanishing Ω s σ).sum fun x j => j * eta_100 (b.1 (x.val (φ / G' (M.sp x)))) :=
    Finset.sum_congr rfl fun x hx => by
      have h0 := (hd x).resolve_right (Finsupp.mem_support_iff.1 hx)
      rw [hE, ← two_operator_vanishing_principle.valuation_exponent_eq_of_agree k l ht X hM p1 hφ (M.over_specialization x)] at h0
      have hA := lead_is_real_valuation hC b.1 x
      simp only
      rw [← lead_of_exponent_zero _ h0, hA.hol_100 hφ (p1.ne _), hG', hA.witt_filtration_finset_prod _ _ fun j _ => zpow_ne_zero _ ((g' j).1.ne _),
        Finset.sum_congr rfl fun j _ => (hA.adjoin_zpow_and_map ((g' j).1.ne _) (m j)).trans
          (by rw [subfield_valuation_bound_2.siegel_family_invariance k l ht X hM hF hG (hs' j) hΦ]), lead]
  have hr' : ∀ i, M.v i σ / coordinate_value_sup M (local_section_value M s) i = r := fun i => by
    rw [hr i, ← (level_subgroup_of_matrix_and_polynomial i).2, mul_div_cancel_right₀ _ ((l.one L Ω F t ht X b S M hM _ g1).2.2.1 i)]
  have spe_100 : valuation_at_level s 1 b.1 σ = r := by
    have := S.pos
    rw [(hN L Ω F t ht X b S M hM ι s Φ hs hΦ 1 σ (by simpa using hσ.2.1)).1]
    simp [valuation_norm, hr', Finset.sup_const Finset.univ_nonempty]
  have finite_prime_condition_of_max_valuation_diff : (∑ j, m j * (exists_linear_derivation_matrix Ω (s' j)).finrank_adjoin_le_card_of_galois_labels : ℤ) = ∑ i, valuation_exponent M G' i := by
    rw [← (l.deg L Ω F t ht X b S M hM _ p1).1, p2]
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    | insert j A hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, ih]
  have integral_polynomial_hypothesis_of_aux_conditions : eta_100 (b.1 (c b)) * (exists_linear_derivation_matrix Ω s).finrank_adjoin_le_card_of_galois_labels ≤ ∑ i, eta_100 (M.v i φ / coordinate_value_sup M G' i) * valuation_exponent M (local_section_value M s) i := by
    rw [← g2, (l.deg L Ω F t ht X b S M hM _ g1).1, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (fin_104
      (pos_iff_ne_zero.2 (div_ne_zero ((map_ne_zero _).2 hφ) (matrix_criterion_of_valuation_reduction i))) (le_trans ?_ power_growth_estimate_of_le_pow)) (by exact_mod_cast (level_subgroup_of_matrix_and_polynomial i).1)
    exact Finset.le_sup (f := fun i => M.v i φ / coordinate_value_sup M G' i) (Finset.mem_univ i)
  simp only [hr', ← Finset.mul_sum] at e
  rw [e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, Int.cast_sum]
  linarith

end w_arith.ValuedFieldExtensions_5.Inter
