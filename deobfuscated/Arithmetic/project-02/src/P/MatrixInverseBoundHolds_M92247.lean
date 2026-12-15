import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_inverse_bound_holds : matrix_inverse_bound := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs e l n s hO h
  have hC := T.exists_map_of_projective_relations.has_100
  have n1 := (hE _ e.2).1
  have valuation_det_le_of_span : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt ((hc e).inv_product_pos_and_le_inv_mul_pow.2 n1)).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp valuation_det_le_of_span
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have hV := (hc e).verts
  have map_zeta_ratio_inv_action : (C e).m (C e).z = 1 := (hc e).coord ▸ (hc e).mid.1.valuation_eq_one_of_presentation
  have z0 : (C e).z ≠ 0 := fun h => by simp [h] at map_zeta_ratio_inv_action
  have exists_factorial_unit_threshold_of_std : M.gen X e.1 = (C e).z / X.D (C e).z := by
    rw [AnalyticLocalSection.gen, if_pos n1, (hc e).coord, div_eq_inv_mul (M.par e.1) (algebraMap Ω F _), ← map_inv₀,
      ← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ ((map_ne_zero _).mpr (inv_ne_zero c0))]
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ : ∃ κ, (M.section_of_specialization I sp p).gen X (S.field_ring_property_of_local_comparison C e l) = M.gen X e.1 * κ ∧ (C e).m κ = 1 ∧
      ((C e).pt l).valuation_pow_degree_le_of_total_degree_le ((C e).red κ) = 0 := by
    have r1 : (C e).red 1 = 1 := hV.pow_succ_le_sup ()
    have g1 : ∀ γ ∈ I.induced_field_family.filtration_data_of_injective_cast, (M.section_of_specialization I sp p).gen X γ = p γ / X.D (p γ) := fun γ h =>
      congrArg (· / _) (if_pos h)
    have g2 : ∀ γ ∉ I.induced_field_family.filtration_data_of_injective_cast, (M.section_of_specialization I sp p).gen X γ = 1 / X.D (p γ) := fun γ h => congrArg (· / _) (if_neg h)
    rw [exists_factorial_unit_threshold_of_std]
    rcases l with _ | l
    · refine ⟨-1, ?_, by simp, ?_⟩
      · refine (g1 _ ((hs.nodes.2 e _).mpr (.inl rfl))).trans ?_
        rw [hs.inf, X.D.leibniz_inv, smul_eq_mul]
        by_cases h : X.D (C e).z = 0
        · simp [h]
        · field_simp
      · rw [show (C e).red (-1) = -(C e).red 1 from hV.reduction_neg (i := ()) (by simp), r1, Place_1.order_neg_one _ hC.intermediate_field_polynomial_condition_holds_6]
    by_cases h : l = 0
    · refine ⟨1, ?_, by simp, by rw [r1, Place_1.neighborhood_condition_prod _ hC.intermediate_field_polynomial_condition_holds_6]⟩
      refine (g1 _ ((hs.nodes.2 e _).mpr (.inr (by rw [h])))).trans ?_
      rw [hs.fin, h]
      simp
    · refine ⟨(C e).z⁻¹, ?_, by simp [map_zeta_ratio_inv_action], ?_⟩
      · refine (g2 _ fun h' => by simpa [h] using (hs.nodes.2 e _).mp h').trans ?_
        rw [hs.fin, map_sub, X.D.map_algebraMap, sub_zero]
        field_simp
      · have := (C e).line.fin l 0
        rw [if_neg h, map_zero, sub_zero] at this
        rw [show (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ from hV.red_inv_of_valuation_one (i := ()) map_zeta_ratio_inv_action,
          Place_1.valuation_exponent_inv_3 _ hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero (i := ()) map_zeta_ratio_inv_action.le).mp map_zeta_ratio_inv_action),
          show (C e).normal_level_of_local_section.red () (C e).z = (C e).X.x from (hV.frame ()).2, this, neg_zero]
  have m1 := (hc e).mid.2 _ hO
  have dot_product_singleton_words := (T.valuation_transfer_condition_3 L Ω F t₀ hB X b S M hM e.1 _ _ c0 (hc e).inv_product_pos_and_le_inv_mul_pow (hc e).mid).1 _ hO
  have ad_cube_apply_eq_ad_apply := ((hV.witt_reduction_eq_iff (i := ()) m1 ((hV.ext () _).trans_le (b.valuation_algebra_map_le_one _))).mpr dot_product_singleton_words).trans
    (hV.map_algebra_map_eq_algebra_map_residue () _)
  have number_field_polynomial_data_2 : (C e).m (κ ^ n) ≤ 1 := by simp [mul_106]
  have com_109 : (C e).red κ ≠ 0 := (hV.valuation_eq_one_iff_red_ne_zero (i := ()) mul_106.le).mp mul_106
  have core_condition_22 : (C e).red (s * (M.gen X e.1 * κ) ^ n) =
      algebraMap L (C e).K (e.1.2.val (local_sections_eq_near_of_eq X M n e.1 s)) * (C e).red κ ^ n := by
    rw [mul_pow, ← mul_assoc]
    exact (hV.reduce_prime_pow_mul () _ _ m1 number_field_polynomial_data_2).trans (congrArg₂ (· * ·) ad_cube_apply_eq_ad_apply (hV.reduction_pow (i := ()) mul_106.le n))
  change ((C e).pt l).val ((C e).red (s * (M.section_of_specialization I sp p).gen X (S.field_ring_property_of_local_comparison C e l) ^ n)) ≠ 0
  have zero_dependent_over_transport : ((C e).pt l).valuation_pow_degree_le_of_total_degree_le (algebraMap L (C e).K (e.1.2.val (local_sections_eq_near_of_eq X M n e.1 s)) * (C e).red κ ^ n) = 0 := by
    rw [Place_1.valuation_mul_constant _ hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition h, Place_1.valuation_exponent_pow _ hC.intermediate_field_polynomial_condition_holds_6 com_109, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, mul_zero]
  rw [shifted_commutator_sandwich_eq_zero, core_condition_22]
  exact (Place_1.value_ne_zero_iff_order_eq_zero _ hC (mul_ne_zero ((map_ne_zero _).mpr h) (pow_ne_zero _ com_109)) (.inr zero_dependent_over_transport.ge)).mpr zero_dependent_over_transport

end w_arith.ValuedFieldExtensions_5.Loc
