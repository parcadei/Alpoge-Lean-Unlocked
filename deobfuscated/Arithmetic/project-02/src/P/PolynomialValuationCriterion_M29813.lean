import P.NormalLevelSubgroup_M70914
import P.SupportPartialDegreeAdd_M13587

namespace w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion

open Module TensorProduct
open scoped NNReal Classical

theorem polynomial_valuation_criterion_4 : integral_root_condition := by
  intro cl hK hD hL k F _ _ _ _ X E i P hi
  obtain ⟨hloc, exists_map_of_projective_relations⟩ := hK k F X
  have hz := P.rec_101 cl.algebraic_extension_condition_3
  have h_loc_8439 := P.homogeneous_reduction_ne_zero cl.algebraic_extension_condition_3
  set z := P.exists_bounded_homogeneous_reduction
  obtain ⟨h0, hKP⟩ := X.canonical_order_of_uniformizer cl.field_algebra_condition cl.continuous_polynomial_eq cl.field_algebra_condition_10 cl.field_extension_condition_11 P hz
  have aev_100 := (hD k F X P z hz).2
  set δ := (X.D z)⁻¹ • X.D with hδ
  let V : Submodule k F := (galois_double_theta_translate k E).comap (LinearMap.mulLeft k (z ^ (-E P))) ⊓ exists_column_choice_for_det_product P 0
  have reg : ∀ j, ∀ s ∈ box (exists_column_choice_for_det_product P 0) V, P.finrank_le_sum_local_contributions 0 (exists_congruent_lift_of_small_coordinates δ j s) := fun j s hs =>
    box_induction (p := fun s => P.finrank_le_sum_local_contributions 0 (exists_congruent_lift_of_small_coordinates δ j s))
      (fun u hu q hq => by
        simpa [tensor_iterate_apply] using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((hloc _ _ _).1 hu) ((aev_100 q ((hloc _ _ _).1 hq.2)).1 j))
      (fun s s' h h' => by rw [map_add]; exact cl.to_add_valuation_1 k F P 0 _ _ h h') hs
  have cont_diff_at_smul_fderiv_apply : ∀ f, P.finrank_le_sum_local_contributions 0 f → ∀ s ∈ box (exists_column_choice_for_det_product P 0) V, f • s ∈ box (exists_column_choice_for_det_product P 0) V := fun f hf s hs =>
    smul_mem_box_left (fun u hu => (hloc _ _ _).2 (by simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 hf ((hloc _ _ _).1 hu))) hs
  have main : ∀ m ≤ i, ∃ t ∈ box (exists_column_choice_for_det_product P 0) V ⊓ exists_computable_phase_bound δ m, exists_congruent_lift_of_small_coordinates δ m t = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro hm
    obtain ⟨q, hq, tan_101, ho⟩ : ∃ q ∈ V, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = m := by
      obtain ⟨f, hf, eq_zero_of_rat_mul_integral, ho⟩ := (exists_map_of_projective_relations (E - .single P (m : ℤ))).2.2.2.2.1 (by rw [total_degree_aeval_le_of_affine_1, weight_single_1]; omega) P
      have h1 : P.valuation_pow_degree_le_of_total_degree_le (z ^ E P * f) = m := by
        rw [cl.intermediate_field_polynomial_condition_holds_6 k F P _ _ (zpow_ne_zero _ h_loc_8439) eq_zero_of_rat_mul_integral, P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz]
        simp only [Finsupp.sub_apply, Finsupp.single_eq_same] at ho
        omega
      refine ⟨_, ⟨?_, (hloc _ _ _).2 (Or.inr (by omega))⟩, mul_ne_zero (zpow_ne_zero _ h_loc_8439) eq_zero_of_rat_mul_integral, h1⟩
      have := theta_translate_mono cl.algebraic_extension_condition_1 (sub_le_self E (Finsupp.single_nonneg.2 (by positivity))) hf
      simpa [zpow_ne_zero _ h_loc_8439] using this
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := aev_100 q (Or.inr (by omega))
    have eva_104 := (definable_formula_exists_arrays m).1 (Or.inr ho.ge)
    have definable_exists_finite_coefficient_data : ¬P.finrank_le_sum_local_contributions 1 (δ^[m] q) := fun h => by
      have := (definable_formula_exists_arrays (m + 1)).2 fun j hj => (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (eva_104 j) fun e =>
        e ▸ (P.place_val_eq_zero_iff cl (bracket_quadratic_form_le m)).2 h
      rw [P.filtration_iff_le_valuation tan_101] at this
      omega
    have elim : ∀ j ≤ m, ∃ r ∈ box (exists_column_choice_for_det_product P 0) V ⊓ exists_computable_phase_bound δ j, ∀ l, P.finrank_le_sum_local_contributions 1 (exists_congruent_lift_of_small_coordinates δ l r - δ^[l] q) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨1 ⊗ₜ q, ⟨tmul_mem_box ((hloc _ _ _).2 (Or.inr (P.neighborhood_condition_prod cl.intermediate_field_polynomial_condition_holds_6).ge)) hq,
          by simp [eq_zero_of_valuation_independence]⟩, fun l => Or.inl (by simp [tensor_iterate_apply])⟩
      | succ j h_loc_16660 =>
        intro hj
        obtain ⟨r, hr, h⟩ := h_loc_16660 (by omega)
        obtain ⟨t, ht, mem_base_of_mem_dvr_localizations⟩ := ih j (by omega) (by omega)
        have h1 : P.finrank_le_sum_local_contributions 1 (exists_congruent_lift_of_small_coordinates δ j r) := by
          simpa using cl.to_add_valuation_1 k F P 1 _ _ (h j) ((P.place_val_eq_zero_iff cl (bracket_quadratic_form_le j)).1 (eva_104 j (by omega)))
        refine ⟨r - exists_congruent_lift_of_small_coordinates δ j r • t, ⟨sub_mem hr.1 (cont_diff_at_smul_fderiv_apply _ (reg j r hr.1) t ht.1), ?_⟩, fun l => ?_⟩
        · rw [filtration_inf_ker]
          exact ⟨sub_mem hr.2 (smul_mem_phase_bound _ ht.2), by simp [coordinate_lift_smul, mem_base_of_mem_dvr_localizations]⟩
        · rw [map_sub, coordinate_lift_smul, sub_right_comm]
          exact P.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 (h l) (by simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h1 (reg l t ht.1))
    obtain ⟨r, hr, h⟩ := elim m le_rfl
    have h1 : ¬P.finrank_le_sum_local_contributions 1 (exists_congruent_lift_of_small_coordinates δ m r) := fun h' => definable_exists_finite_coefficient_data (by simpa using P.local_bound_sub cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 h' (h m))
    have h2 : exists_congruent_lift_of_small_coordinates δ m r ≠ 0 := fun h' => h1 (Or.inl h')
    have h3 := reg m r hr.1
    rw [P.filtration_iff_le_valuation h2] at h1 h3
    exact ⟨(exists_congruent_lift_of_small_coordinates δ m r)⁻¹ • r, ⟨cont_diff_at_smul_fderiv_apply _ (P.inverse_local_contribution cl h2 (by omega)) r hr.1, smul_mem_phase_bound _ hr.2⟩,
      by rw [coordinate_lift_smul, inv_mul_cancel₀ h2]⟩
  obtain ⟨t, ht, mem_base_of_mem_dvr_localizations⟩ := main i le_rfl
  obtain ⟨h1, h2⟩ := hL k F δ (X.D z) (z ^ E P * (X.D z)⁻¹ ^ i) (z ^ (-E P)) i t ht.2
  rw [hδ, smul_inv_smul₀ h0] at h1 h2
  refine ⟨_, ⟨tmul_mul_mem_box (U' := V) (fun u hu => (hloc _ _ _).2 ?_) (fun q hq => hq.1) ht.1, h1⟩, ?_⟩
  · have : P.valuation_pow_degree_le_of_total_degree_le (z ^ E P * (X.D z)⁻¹ ^ i) = E P + i * X.K P := by
      rw [cl.intermediate_field_polynomial_condition_holds_6 k F P _ _ (zpow_ne_zero _ h_loc_8439) (pow_ne_zero _ (inv_ne_zero h0)), P.valuation_exponent_zpow_1 cl.intermediate_field_polynomial_condition_holds_6 h_loc_8439, hz,
        P.valuation_exponent_pow cl.intermediate_field_polynomial_condition_holds_6 (inv_ne_zero h0), P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 h0, hKP, mul_one]
    simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (Or.inr this.ge) ((hloc _ _ _).1 hu)
  · rw [h2, ← hδ, mem_base_of_mem_dvr_localizations, zpow_neg, inv_pow]
    have := zpow_ne_zero (E P) h_loc_8439
    field_simp

end w_arith.IntermediateFieldIndependence_2.ValuationIntegralityCriterion
