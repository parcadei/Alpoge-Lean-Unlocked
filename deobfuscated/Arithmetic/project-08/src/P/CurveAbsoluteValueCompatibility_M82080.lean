module
public import P.ConstantOfRelativeDegreeZero_M15141

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.IntegralIntermediateField_2
open Polynomial IntermediateField Module Finset

theorem curve_absolute_value_compatibility : Corollaries_1.Curves_1.absolute_value_valuation_compatibility_5 := by
  intro k K _ _ _ _ hK t ht
  have := curve_finite_over_parameter hK ht
  have exc_101 := derivation_ne_zero_of_transcendental_1 ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨h_loc_16306, h_loc_12779, h_loc_16935⟩ := exists_integral_basis_over_adjoin ht
  have hb₀ : IntegralThetaFamily k t (h_loc_16306 ∘ finCongr hm.symm) :=
    { integral := fun l => h_loc_12779 _
      integral_solution_of_inverse_matrices := fun f hf => by
        obtain ⟨c, hc⟩ := h_loc_16935 f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * h_loc_16306 l).symm }
  obtain ⟨ω₁, h_loc_17703⟩ := exists_theta_family_of_integral ⟨_, hb₀⟩
  obtain ⟨ω₂, h_arg_5460, h_loc_16433⟩ := exists_modified_integral_basis hK.2 ht hcard h_loc_17703 0
  obtain ⟨ω, stable_subspace_of_commuting_span, h1, trace_bound_of_entry_bounds⟩ := exists_trace_normalized_basis ht h_arg_5460 0 h_loc_16433
  have hli := stable_subspace_of_commuting_span.1.integral_extension_map hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have h_loc_11017 : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => stable_subspace_of_commuting_span.1.integral_solution_of_inverse_matrices _ ((stable_subspace_of_commuting_span.1.integral l).mul (stable_subspace_of_commuting_span.1.integral l'))
  choose table htable using h_loc_11017
  obtain ⟨D, hD⟩ := exists_normalized_derivation ht
  let 𝓑 : Med_100 k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => relative_function_degree k t (ω l)
      pow_zero_eq := by rw [hb]; exact h1
      d_zero := by simp only [h1, relative_degree_one_1]
      d_pos := fun l hl => stable_subspace_of_commuting_span.normalized_basis_degree_property hK.2 ht hcard h1 hl
      trace_power_specialization := fun l hl => by rw [hb]; exact trace_bound_of_entry_bounds l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      transition_compatibility := fun l l' a ha => by
        refine stable_subspace_of_commuting_span.lattice_polynomial_combination hK.2 ht hcard (table l l')
          (D := relative_function_degree k t (ω l) + relative_function_degree k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (is_integral_mul_inv_pow_relative_degree exc_101 (stable_subspace_of_commuting_span.1.integral l)).mul
          (is_integral_mul_inv_pow_relative_degree exc_101 (stable_subspace_of_commuting_span.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      trace_dual_basis_mul := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      derivation_eq := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := stable_subspace_of_commuting_span.1.integral_solution_of_inverse_matrices f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := stable_subspace_of_commuting_span.integral_element_basis_estimate hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end Corollaries_1.Curves_1.IntegralIntermediateField_2
