import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem integral_matrix_finset_estimate : integral_matrix_condition_3 := by
  intro cl scaled_det_eq_of_mem_span co lo partial_derivative_relations rc pow_100 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.aev_100 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have aev_100 := fun i => (pow_100 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.finrank_le_sum_local_contributions 0 h → y.finrank_le_sum_local_contributions 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.rec_101 cl.algebraic_extension_condition_3)).2.1 (hI.evaluation_at_injective_places.2 y hy) h).1
  have valuation_det_le_of_span := fun β : S.monodromy_comparison_condition => co L _ (S.X _) β.2 (monodromy_field_element M β) (hM.par β).2.1
  have sum_abs_log_finite_places_le : ∀ x ∈ D, ∀ j, SquareCornerBounds b.1 (x.exists_nonzero_coeff_expansion (exists_common_valuation_denominator M x) j (a (exists_common_valuation_denominator M x))) ((M.sp x).2.exists_nonzero_coeff_expansion (monodromy_field_element M (M.sp x)) j
      (derivation_component M a (M.sp x).1 * (S.X _).D (monodromy_field_element M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun h_mem_1263 => hy (hI.marks.1 h_mem_1263 hx e)) _
      (y.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 ((hM.par _).1.1 y (Or.inl e)) (y.constant_regular_at_place cl.field_algebra_condition _))) j
    rwa [aev_100 _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.filtration_data_of_injective_cast, a (M.par β) / M.par β ∈ M.Pol_101 β ∧
      M.red β.1 (a (M.par β) / M.par β) = monodromy_field_element M β ^ (-1 : ℤ) * (derivation_component M a β.1 * (S.X _).D (monodromy_field_element M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_lt_1216⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have h_mem_1263 : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.adjoint_mem_iff.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.filtration_iff_le_valuation h_lt_1216).1 ((hM.par (S.adj_100 β)).1.1 y (M.over_transform_iff.2 hy))
      have h3 := cl.intermediate_field_polynomial_condition_holds_6 Ω F y _ _ p0 h_lt_1216
      rw [hc, cl.field_algebra_condition Ω F y c c0] at h3
      have h4 := (y.filtration_iff_le_valuation p0).1 h1
      simpa [div_eq_mul_inv] using y.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (reg y h_mem_1263 _ h1) (y.inverse_local_contribution cl p0 (by omega))
    · rw [hM.toCompatibleValuationReductions.reduction_div_of_unit ((le _ _).trans (hM.par β).1.2.1) (scaled_det_eq_of_mem_span.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        aev_100 _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, monodromy_field_element]
  have val : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ y, M.Over y β →
      SquareCornerBounds b.1 (y.val (a (M.par β) / M.par β)) (comparison_value S (derivation_component M a) (monodromy_field_element M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(valuation_det_le_of_span β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (valuation_det_le_of_span β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => sum_abs_log_finite_places_le x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((valuation_det_le_of_span _).2.2.2.2.1 _ _).2 fun l hl => (sum_abs_log_finite_places_le x hx l).plane_interpolation_bound ?_
      rw [((co Ω F X x _ (hI.evaluation_at_injective_places.1 x hx).1).2.2.2.2.1 _ _).1 (hI.evaluation_at_injective_places.1 x hx).2 l hl]
      simp [SquareCornerBounds]
    · refine ((valuation_det_le_of_span _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((valuation_det_le_of_span _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (valuation_det_le_of_span β).2.2.1] at this
      simpa using this
    · rw [monodromy_field_element, ← aev_100 _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.not_mem_iff_fixed.1 c2)
  · obtain ⟨y, hy⟩ := hM.exists_strip_exp_power β
    have hβ' := S.adjoint_mem_iff.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.over_transform_iff.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, h_lt_1216⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.adj_100 β)) / M.par (S.adj_100 β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.has_value_at_add cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.over_transform_iff.2 hy)), e, y.constant_mem_and_eval cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31] at this

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
