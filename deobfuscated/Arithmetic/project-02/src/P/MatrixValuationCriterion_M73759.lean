import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_criterion_1 : matrix_determinant_bound := by
  intro T hI hm L Ω F _ _ _ _ _ _ t₀ hB X b S M hM E c C I sp p hE hc hs hM'
  have hC := T.exists_map_of_projective_relations.has_100
  refine ⟨fun β => ?_, fun e a ha => ?_⟩
  · refine congrArg₂ (· / ·) ?_ (congrArg X.D (hs.padic_complex_valuation_partial_deriv β))
    by_cases h : β ∈ S.filtration_data_of_injective_cast
    · exact ((if_pos ((hs.nodes.1 β).mpr h)).trans (hs.padic_complex_valuation_partial_deriv β)).trans (if_pos h).symm
    · exact (if_neg (mt (hs.nodes.1 β).mp h)).trans (if_neg h).symm
  have n1 := (hE _ e.2).1
  have power_growth_estimate_of_le_pow := (hs.nodes.1 _).mpr n1
  obtain ⟨-, -, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound, -⟩ := hI L Ω F t₀ hB X b _ _ hM' (S.padic_complex_valuation_partial_deriv C e.1)
  have op : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C e.1) = S.field_ring_property_of_local_comparison C e none := I.head e
  have exists_rational_intertwiner_of_weight_vanishing := (hc e).inv_product_pos_and_le_inv_mul_pow.2 n1
  have valuation_det_le_of_span : b.1 (c e.1) ≠ 0 := (zero_le.trans_lt exists_rational_intertwiner_of_weight_vanishing).ne'
  have c0 : c e.1 ≠ 0 := (map_ne_zero _).mp valuation_det_le_of_span
  have c1 : algebraMap Ω F (c e.1) ≠ 0 := (map_ne_zero _).mpr c0
  have x0 : M.par e.1 ≠ 0 := fun h => by simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM e.1).2.2.1
  have base_bound_of_witness : (M.section_of_specialization I sp p).par (S.padic_complex_valuation_partial_deriv C e.1) = M.par e.1 := hs.padic_complex_valuation_partial_deriv _
  have filtered_coefficient_height_estimate : (M.section_of_specialization I sp p).par (I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C e.1)) = algebraMap Ω F (c e.1) / M.par e.1 := by
    rw [op]
    exact (hs.inf e).trans (by rw [(hc e).coord, inv_div])
  have elliptic_quotient_parameter : (M.section_of_specialization I sp p).v (I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C e.1)).1 = (C e).m := by rw [op]; rfl
  have sub : ∀ a ∈ M.Pol_101 e.1, a ∈ (M.section_of_specialization I sp p).ring hC (S.padic_complex_valuation_partial_deriv C e.1) := fun a h =>
    ⟨fun x hx => h.1 x ((hs.cut e none x).mp (op ▸ (M.section_of_specialization I sp p).over_transform_iff.mpr hx)).1, h.2.1,
      elliptic_quotient_parameter ▸ (hc e).mid.2 a h⟩
  have cs : ∀ e₀, b.1 e₀ ≤ b.1 (c e.1) → algebraMap Ω F (e₀ / c e.1) ∈ (M.section_of_specialization I sp p).ring hC (S.padic_complex_valuation_partial_deriv C e.1) :=
    fun e₀ h => (M.section_of_specialization I sp p).algebra_map_mem_of_valuation_le_one hC hM'.toCompatibleValuationReductions _ (by
      rw [map_div₀]
      exact div_le_one_of_le₀ h zero_le)
  have up : ∀ a, comparison_condition_at M e.1 a → comparison_condition_at (M.section_of_specialization I sp p) (S.padic_complex_valuation_partial_deriv C e.1) a := by
    rintro _ ⟨u, hu, v, wed_100, rfl⟩
    obtain ⟨d, -, -, d2⟩ := (hM.par e.1).2.2 n1
    have d3 := congrArg (M.v (S.adj_100 e.1).1) d2
    rw [map_mul, (T.loc.coord L Ω F t₀ hB X b S M hM _).2.2.1, mul_one, hM.ext] at d3
    refine ⟨u, sub u hu, _, mul_mem (cs d (d3 ▸ exists_rational_intertwiner_of_weight_vanishing.le)) (sub v wed_100), ?_⟩
    rw [base_bound_of_witness, filtered_coefficient_height_estimate, map_div₀, ← d2]
    field_simp
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := hm L Ω F t₀ hB X b _ _ hM' _ power_growth_estimate_of_le_pow
  have matrix_reduction_of_auxiliary_bounds : ∀ e₀, b.1 e₀ ≤ 1 → (comparison_condition_at (M.section_of_specialization I sp p) (S.padic_complex_valuation_partial_deriv C e.1) (algebraMap Ω F e₀) ↔ b.1 e₀ ≤ b.1 (c e.1)) :=
    fun e₀ h => by
    have := (hc e).mid.1.valuation_sub_eq_max c0 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at this
    rw [(exists_square_decomposition_of_quartic _ ((M.section_of_specialization I sp p).algebra_map_mem_of_valuation_le_one hC hM'.toCompatibleValuationReductions _ h)).2, base_bound_of_witness, elliptic_quotient_parameter, this, Algebra.algebraMap_eq_smul_one,
      map_smul, l1, smul_eq_mul, mul_one]
  constructor
  · intro h
    obtain ⟨e₀, h0, u, hu, v, wed_100, e1⟩ := (T.loc.split L Ω F t₀ hB X b S M hM e.1).2 a ha
    have h2 : comparison_condition_at M e.1 (a - algebraMap Ω F e₀) := ⟨u, hu, v, wed_100, by rw [e1]; ring⟩
    refine ⟨e₀, (matrix_reduction_of_auxiliary_bounds e₀ h0).mp ?_, h2⟩
    convert derivation_coordinate_eq_sum _ _ h (deriv_eq_sub_base_value _ (neg_mem (one_mem ((M.section_of_specialization I sp p).ring hC _))) _ (up _ h2)) using 1
    ring
  · rintro ⟨e₀, h0, h⟩
    simpa using derivation_coordinate_eq_sum _ _ (up _ h) ((matrix_reduction_of_auxiliary_bounds e₀ (h0.trans (hc e).inv_product_pos_and_le_inv_mul_pow.1.le)).mpr h0)

end w_arith.ValuedFieldExtensions_5.Loc
