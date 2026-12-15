import P.ExistsFiniteIterateRepresentatives_M08185

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical NNReal

theorem h_arg_3860.change_of_uniformizer (cl : Bou_101) (co : local_expansion_and_residue_laws) (la : matrix_integrality_condition_2) (lo : integral_matrix_condition_1) {k F : Type} [Field k]
    [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) {P : Place_1 k F} {z z' f : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (hz' : P.valuation_pow_degree_le_of_total_degree_le z' = 1) (hf : P.finrank_le_sum_local_contributions 1 (f * X.D z)) : P.val (f * X.D z' / z') = P.exists_nonzero_coeff_expansion z 1 (f * X.D z) := by
  have z0 : z ≠ 0 := fun h => by simp [h, P.valuation_eq_exp_neg_order] at hz
  have h_ne_zero_1152 : z' ≠ 0 := fun h => by simp [h, P.valuation_eq_exp_neg_order] at hz'
  obtain ⟨u, rfl⟩ : ∃ u, z' = z * u := ⟨z⁻¹ * z', by field_simp⟩
  have u0 : u ≠ 0 := right_ne_zero_of_mul h_ne_zero_1152
  have hu : P.valuation_pow_degree_le_of_total_degree_le u = 0 := by
    have := cl.intermediate_field_polynomial_condition_holds_6 k F P z u z0 u0
    omega
  have h1 := (((lo k F X 0 _ ((la k F X).2.1 f).1).2 P z hz).1 0 (by simpa using hf) 1 _
    (P.vanishing_order_sub_value cl (Or.inr hu.ge))).1
  have h2 : P.finrank_le_sum_local_contributions 1 (f * X.D u * u⁻¹) := by simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 h1 (P.inverse_local_contribution cl u0 hu)
  have h3 : P.finrank_le_sum_local_contributions 0 (z ^ (-1 : ℤ) * (f * X.D z)) := by
    simpa using P.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 (n := -1) (a := z⁻¹) (Or.inr (by rw [P.valuation_exponent_inv_3 cl.intermediate_field_polynomial_condition_holds_6 z0, hz])) hf
  have h4 : f * X.D (z * u) / (z * u) = z ^ (-1 : ℤ) * (f * X.D z) + f * X.D u * u⁻¹ := by
    simp only [Derivation.leibniz, smul_eq_mul, zpow_neg_one]
    field_simp
    ring
  rw [h4, P.has_value_at_add cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 h3 (P.place_order_antitone zero_le_one h2),
    (P.place_val_eq_zero_iff cl (P.place_order_antitone zero_le_one h2)).2 h2, add_zero, (co k F X P z hz).2.2.2.2.2.2.1 _ h3,
    (co k F X P z hz).2.2.1]
  rfl

theorem integral_matrix_condition_holds_3 : integral_matrix_condition_7 := by
  intro cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr co la lo _ rc L Ω F _ _ _ _ _ _ t ht hg X b S M hM D hD
  refine ⟨2 + ∑ i, 2 * (S.d i).natAbs, fun N hN f hf hr => ?_⟩
  have hz : ∀ x ∈ D, x.valuation_pow_degree_le_of_total_degree_le (exists_common_valuation_denominator M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  have hE : ∀ x, (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) x ≠ 0 → M.sp x ∉ S.filtration_data_of_injective_cast := fun x hx => by
    rw [divisor_sum_single_apply] at hx
    exact hD.2.1 x (by by_contra h; exact hx (if_neg h))
  have h3 : ∀ i, 0 < (-1 - 1) * S.d i + (M.push (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) i).finrank_adjoin_le_card_of_galois_labels := fun i => by
    obtain ⟨x, hx, hi⟩ := hD.2.2 i
    have e1 := Finset.single_le_sum (f := fun x => if (M.sp x).1 = i then (N : ℤ) - 1 else 0)
      (fun _ _ => by split_ifs <;> omega) hx
    have e2 := Finset.single_le_sum (f := fun i => 2 * (S.d i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [multiplicity_eq_fiber_sum, sum_single_filter_apply D _ fun x => (M.sp x).1 = i]
    simp only [if_pos hi] at e1
    omega
  have h4 := Finset.sum_pos (fun i _ => h3 i) (Finset.univ_nonempty_iff.2 S.pos)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_degree_push, scaled_det_eq_of_mem_span.degree L Ω F t ht X b S M hM.pre] at h4
  obtain ⟨w, hw, wed_100, hrf⟩ := (exists_finite_iterate_representatives cl scaled_det_eq_of_mem_span definable_of_prime_presentations rr ht hg hM (-1) _ ∅ hE (by simp) (by simp) (fun i _ => h3 i) h4).2 f
    (Submodule.subset_span ⟨fun i => (mem_place_ring_iff cl).2 fun P => by
      have h := (local_condition_shift_iff co (hf ⟨i, P⟩).1 _ _).2 (hf ⟨i, P⟩).2
      refine P.place_order_antitone (le_of_eq ?_) h
      rw [Finsupp.add_apply, push_sum_single_apply M hD.1 _ ⟨i, P⟩, Finsupp.smul_apply, (scaled_det_eq_of_mem_span.skel L S).2.1]
      split_ifs with c1 c2 c2
      · obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c2
        exact absurd c1 (e ▸ hD.2.1 x hx)
      all_goals simp, fun β hβ => by
      have key : ∀ γ ∈ S.filtration_data_of_injective_cast, γ.2.val (f γ.1 * S.gen γ ^ (-1 : ℤ)) = comparison_value S f (monodromy_field_element M) γ := fun γ hγ => by
        have h := (hf γ).2
        rw [if_neg fun c => by
          obtain ⟨x, hx, e⟩ := Finset.mem_image.1 c
          exact hD.2.1 x hx (e ▸ hγ), if_pos hγ] at h
        rw [FiniteFieldFamily.gen, if_pos hγ, zpow_neg_one, inv_div, ← mul_div_assoc]
        exact h_arg_3860.change_of_uniformizer cl co la lo _ (hf γ).1 (γ.2.rec_101 cl.algebraic_extension_condition_3) h
      rw [key β hβ, key _ (S.adjoint_mem_iff.2 hβ), eq_neg_of_add_eq_zero_left (hr β hβ)]
      simp⟩)
  refine ⟨w, (interpolation_iff_divisor_mem cl co hz w).2 hw, fun i => by simpa [AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] using wed_100 i, ?_⟩
  rw [← hrf]
  funext i
  simp [derivation_component, AnalyticLocalSection.cusp_norm_bounds]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
