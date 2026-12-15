import P.GradedCoefficientSystem_M40050

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace FunctionFieldSupport

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem residue_mul_eq_zero_of_gap_relations (hR : polynomial_descent_condition_1) (X : Frame k F) (P : Place_1 k F) : X.exists_residue_specialization P 0 = 0 := by
  have h := (hR k F X P 0 0 0).1
  simpa using h

theorem place_condition_insert (hP : polynomial_extension_condition_13) {a : Derivation ℤ F F} {D : Finset (Place_1 k F)} {N : ℕ}
    (h : derivation_place_condition a D (fun P => P.exists_bounded_homogeneous_reduction) N) (y : Place_1 k F) :
    derivation_place_condition a (insert y D) (fun P => P.exists_bounded_homogeneous_reduction) (N + 1) := by
  refine ⟨fun P h_loc_14536 => ⟨P.rec_101 hP, ?_⟩, fun P h_loc_14536 => h.2 P fun hm => h_loc_14536 (Finset.mem_insert_of_mem hm)⟩
  by_cases hD : P ∈ D
  · exact P.place_order_antitone (by push_cast; omega) (h.1 P hD).2
  · exact P.place_order_antitone (by push_cast; omega) (h.2 P hD)

end FunctionFieldSupport

theorem integral_matrix_finsupp_property : integral_matrix_lifting := by
  intro hL h_arg_7081 h_arg_9178 h_loc_5865 h_loc_2605 k F _ _ _ _ X d a y c hlift galois_compatibility_of_surjective_hom
  obtain ⟨⟨D, N, h_arg_14082⟩, -⟩ := h_loc_5865 k F X d a hlift
  have h_ne_zero_828 := hL.algebraic_extension_condition_3
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hDz : ∀ P : Place_1 k F, X.D P.exists_bounded_homogeneous_reduction ≠ 0 ∧ X.K P = -(P.valuation_pow_degree_le_of_total_degree_le (X.D P.exists_bounded_homogeneous_reduction)) := fun P =>
    X.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 P (P.rec_101 h_ne_zero_828)
  have h_loc_14536 := FunctionFieldSupport.place_condition_insert h_ne_zero_828 h_arg_14082 y
  let u : Place_1 k F → F := fun P => if P = y then algebraMap k F c * P.exists_bounded_homogeneous_reduction⁻¹ else 0
  let h : Place_1 k F → F := fun P => (u P - a P.exists_bounded_homogeneous_reduction) / X.D P.exists_bounded_homogeneous_reduction
  have h_loc_16134 := (hL.dual_intermediate_field_bound k F X (-X.K) (insert y D) h).2 ?_
  swap
  · intro q hq
    have rat_norm_inv_two_le_one : q ∈ X.R 2 0 := by
      have he : (1 : ℤ) • X.K + -(-X.K) = (2 : ℤ) • X.K + 0 := by
        rw [neg_neg, one_smul, two_smul, add_zero]
      unfold Frame.R at hq ⊢
      rwa [he] at hq
    have hsplit : ∀ P, X.exists_residue_specialization P (h P * q) =
        X.exists_residue_specialization P (u P * q / X.D P.exists_bounded_homogeneous_reduction) - X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) := by
      intro P
      have e : h P * q = u P * q / X.D P.exists_bounded_homogeneous_reduction + algebraMap k F (-1) * (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) := by
        simp only [h, map_neg, map_one]
        ring
      rw [e, (hL.field_algebra_condition_23 k F X P _ _ 0).1, (hL.field_algebra_condition_23 k F X P _ 0 (-1)).2]
      ring
    rw [Finset.sum_congr rfl (fun P _ => hsplit P), Finset.sum_sub_distrib]
    have h1 : ∑ P ∈ insert y D, X.exists_residue_specialization P (u P * q / X.D P.exists_bounded_homogeneous_reduction) = c * eval_two_relation_of_algebraic_coefficients X 2 y.exists_bounded_homogeneous_reduction y 0 q := by
      rw [Finset.sum_eq_single_of_mem y (Finset.mem_insert_self y D)]
      · simp only [u, ↓reduceIte]
        rw [show algebraMap k F c * y.exists_bounded_homogeneous_reduction⁻¹ * q / X.D y.exists_bounded_homogeneous_reduction =
            algebraMap k F c * (y.exists_bounded_homogeneous_reduction⁻¹ * q / X.D y.exists_bounded_homogeneous_reduction) by ring,
          (hL.field_algebra_condition_23 k F X y _ 0 c).2]
        congr 1
        unfold Frame.exists_residue_specialization eval_two_relation_of_algebraic_coefficients
        rw [show y.exists_bounded_homogeneous_reduction⁻¹ * q / X.D y.exists_bounded_homogeneous_reduction / X.D y.exists_bounded_homogeneous_reduction =
            y.exists_bounded_homogeneous_reduction ^ (-1 : ℤ) * (q / X.D y.exists_bounded_homogeneous_reduction ^ (2 : ℤ)) by rw [zpow_neg_one, zpow_two]; ring,
          (h_arg_7081 k F X y y.exists_bounded_homogeneous_reduction (y.rec_101 h_ne_zero_828)).2.2.1]
        norm_num
      · intro P _ h_loc_15097
        simp only [u, h_loc_15097, ↓reduceIte, zero_mul, zero_div]
        exact FunctionFieldSupport.residue_mul_eq_zero_of_gap_relations hL.field_algebra_condition_23 X P
    have h2 : ∑ P ∈ insert y D, X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = translated_coordinate_estimate X a q := by
      rw [h_loc_2605 k F X d a (insert y D) (fun P => P.exists_bounded_homogeneous_reduction) (N + 1) hlift h_loc_14536 q rat_norm_inv_two_le_one]
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold Frame.exists_residue_specialization
      congr 1
      ring
    rw [h1, h2, galois_compatibility_of_surjective_hom q rat_norm_inv_two_le_one, sub_self]
  obtain ⟨f, bracket_cartan_lowering, hfN⟩ := h_loc_16134
  have szp_100 : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction + f * X.D P.exists_bounded_homogeneous_reduction - u P) := by
    intro P
    obtain ⟨hD0, hK⟩ := hDz P
    have hfh : P.finrank_le_sum_local_contributions (X.K P) (f - h P) := by
      by_cases hP : P ∈ insert y D
      · simpa [Finsupp.neg_apply] using bracket_cartan_lowering P hP
      · have hf := hfN P hP
        simp only [Finsupp.neg_apply, neg_neg] at hf
        have h_loc_15097 : P ≠ y := fun e => hP (e ▸ Finset.mem_insert_self y D)
        have ha : P.finrank_le_sum_local_contributions 0 (a P.exists_bounded_homogeneous_reduction) := h_arg_14082.2 P fun e => hP (Finset.mem_insert_of_mem e)
        have hi : P.finrank_le_sum_local_contributions (X.K P) (X.D P.exists_bounded_homogeneous_reduction)⁻¹ := Or.inr (by rw [P.valuation_exponent_inv_3 hM hD0, hK])
        have hh : P.finrank_le_sum_local_contributions (X.K P) (h P) := by
          have e : h P = -a P.exists_bounded_homogeneous_reduction * (X.D P.exists_bounded_homogeneous_reduction)⁻¹ := by
            simp only [h, u, h_loc_15097, ↓reduceIte]
            ring
          rw [e]
          simpa using P.place_bound_const_mul hM (P.local_bound_neg hM ha) hi
        exact P.local_bound_sub hM hA hf hh
    have e : a P.exists_bounded_homogeneous_reduction + f * X.D P.exists_bounded_homogeneous_reduction - u P = (f - h P) * X.D P.exists_bounded_homogeneous_reduction := by
      simp only [h]
      rw [sub_mul, div_mul_cancel₀ _ hD0]
      ring
    rw [e]
    have hm := P.place_bound_const_mul hM hfh (show P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le (X.D P.exists_bounded_homogeneous_reduction)) (X.D P.exists_bounded_homogeneous_reduction) from Or.inr le_rfl)
    rw [hK] at hm
    simpa using hm
  have wed_100 := ((h_arg_9178 k F X).2.1 f)
  refine ⟨a + exists_finite_valuation_test X f, fun c' => ?_, ?_, fun P h_loc_15097 => ?_⟩
  · rw [Derivation.add_apply, hlift c', wed_100.1 c']
    simp
  · have e : (a + exists_finite_valuation_test X f) y.exists_bounded_homogeneous_reduction - c • y.exists_bounded_homogeneous_reduction⁻¹ = a y.exists_bounded_homogeneous_reduction + f * X.D y.exists_bounded_homogeneous_reduction - u y := by
      rw [Derivation.add_apply, wed_100.2, Algebra.smul_def]
      simp [u]
    rw [e]
    exact szp_100 y
  · have e : (a + exists_finite_valuation_test X f) P.exists_bounded_homogeneous_reduction = a P.exists_bounded_homogeneous_reduction + f * X.D P.exists_bounded_homogeneous_reduction - u P := by
      rw [Derivation.add_apply, wed_100.2]
      simp [u, h_loc_15097]
    rw [e]
    exact szp_100 P

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
