import P.ExistsFiniteEvalExpansion_M19701
import P.ValuationBoundOfCanonicalData_M31002

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open small_range_analytic_section_condition in
theorem valuation_generator_condition_holds : valuation_generator_condition_1 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam n N G k ω la c d d' hF hG hL hN hS hl h
  have pre := hP.model.pre
  obtain ⟨d₀, hd₀, exists_small_nonzero_ideal_element_1, -⟩ := h.padic_complex_valuation_partial_deriv
  have analytic_at_of_local_condition : ∀ j, la j ≠ 0 := fun j h0 => by simpa [h0] using hl.size j
  have exists_integral_commutator_expansion : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∃ β, EtaleSolution M P β V ∧ V.valuation (indexed_univariate_polynomial M P β) = 1 ∧
      exists_injective_matrix_extension d V = V.valuation (G β) ∧ (V = ⊤ ∨ ∃ y : Place_1 Ω F, y.R = V ∧ M.sp y = β) := fun V hV => by
    obtain ⟨β, hO, hc⟩ := exists_power_series_solution_1 (X := E.X) o.k o.transcendence_basis_specialization_step hB pre V hV
    refine ⟨β, ⟨hO, ?_⟩, valuation_atlas_compatibility hP hV hO, (exists_small_nonzero_ideal_element_1 V).trans (hd₀.size β V hO), hc⟩
    rw [← V.valuation_le_one_iff, map_div₀, valuation_atlas_compatibility hP hV hO, div_one, V.valuation_le_one_iff]
    exact monodromy_comparison_of_atlas hP hO _ (.inr rfl)
  have fill : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
      i.s • up F e ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V ⊓ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d') V := fun V hV i hi e => by
    obtain ⟨β, hβ, hx, hs, -⟩ := exists_integral_commutator_expansion V hV
    have a0 : G β * indexed_univariate_polynomial M P β ^ k β ≠ 0 := mul_ne_zero (hG.exists_finite_bihomogeneous_relations.ne β) (pow_ne_zero _ fun h0 => by simp [h0] at hx)
    have a1 : i.s / (G β * indexed_univariate_polynomial M P β ^ k β) ∈ V := by
      rw [← valuation_aeval_le_pow V a0, map_mul, map_pow, hx, one_pow, mul_one, ← hs]
      exact Finset.le_sup (f := fun i => V.valuation i.s) hi
    convert h.fill β V hβ (Submodule.sum_mem _ (t := Finset.univ) fun j _ =>
      smul_mem_integral_differential_span (hV (e j / la j)) (smul_mem_scaled_chart_1 a0 a1 ⟨j, rfl⟩)) using 1
    ext j
    · have := (map_ne_zero (algebraMap Ω F)).2 (analytic_at_of_local_condition j)
      simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, apply_ite (algebraMap Ω F)]
      field_simp
    · simp [up, Prod.snd_sum]
  refine ⟨⟨⟨?_, ?_⟩, fun V hV => ?_⟩, fun V hV i hi e => (fill V hV i hi e).1, fun V hV i hi e => (fill V hV i hi e).2⟩
  · obtain ⟨i, hi, -⟩ := Finset.mem_image.1 (Finset.mem_coe.1 (h.exists_uniformization_lattice.2.ge (Set.mem_insert _ _)))
    exact ⟨i, hi, h.exists_uniformization_lattice.1 i hi ▸ one_ne_zero⟩
  · rw [eq_top_iff, h.exists_uniformization_lattice.2, ← (Pi.basisFun Ω (Fin ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (Submodule.smul_mem_iff _ (analytic_at_of_local_condition j)).1 (Submodule.subset_span (.inr ⟨j, ?_⟩))
    simp [← Pi.single_smul]
  obtain ⟨β, hβ, hx, hs, hc⟩ := exists_integral_commutator_expansion V hV
  have h_le_1258 := o.valued_subfield_data L Ω F t hB hg E.X E.l E.k hE.can b S M P hP β V hβ.1
  rw [max_eq_left ((V.valuation_le_one_iff _).2 (hV t)), one_pow] at h_le_1258
  have hl : E.l.sup V.valuation = (V.valuation (M.gen E.X β))⁻¹ ^ 3 := by
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left h_le_1258
  have h_loc_10308 := compatible_local_factor_comparison o.k o.transcendence_basis_specialization_step hB pre hG.exists_finite_bihomogeneous_relations hG.exists_linear_derivation_matrix hc
  have hsg := h.top β V hβ
  rw [map_pow, map_inv₀] at h_loc_10308
  rw [map_div₀, map_mul, map_pow, hx, one_pow, mul_one, div_eq_mul_inv] at hsg
  refine ⟨by rw [hs, h_loc_10308, hl, ← pow_mul, ← pow_mul, Nat.mul_comm],
    by rw [hsg, h_loc_10308, hl, ← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm], fun i hi j => ?_⟩
  have c1 : ∀ a, V.valuation (algebraMap Ω F a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (hV a)
  have a1 := witt_lift_of_coordinate_congruence (LinearMap.proj j ∘ₗ LinearMap.fst F (Fin ρ → F) F) (V.valuation (G β)) (by
    rintro _ ⟨_, rfl | ⟨j, rfl⟩, rfl⟩ <;> simpa [up, hx] using mul_le_of_le_one_right' (c1 _))
    (h.sec β V hβ _ (Finset.mem_image_of_mem _ hi))
  have a2 := (V.valuation_le_one_iff _).2 (curve_discriminant_estimate o.k o.transcendence_basis_specialization_step hB hP hF hc β (.inl rfl) j)
  rw [map_mul, map_div₀, hx, one_div] at a2
  rw [hs, ← sub_add_sub_cancel _ (i.g.2 * lam β j), ← mul_sub]
  refine V.valuation.map_add_le a1 ?_
  rw [map_mul]
  exact (mul_le_mul_left ((Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) hi).trans_eq hsg) _).trans
    ((mul_assoc _ _ _).trans_le (mul_le_of_le_one_right' a2))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
