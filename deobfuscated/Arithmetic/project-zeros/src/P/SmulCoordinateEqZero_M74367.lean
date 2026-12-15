module

public import P.WeightedChartCondition_M85788
public import P.LocalPrimeConditionOfGluing_M26387
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsBoundAfterMatrixMap_M75375

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

private theorem smul_coordinate_eq_zero {p : ℕ} [Fact p.Prime] {v : prime_residue_space_3 p} {l : ℕ} (c : witt_vector_ring p) (h : v l = 0) :
    (c • v) l = 0 := by
  rw [Finsupp.smul_apply, h, _root_.smul_zero]

private theorem coordinate_ne_zero_of_smul_ne_zero {p : ℕ} [Fact p.Prime] {v : prime_residue_space_3 p} {l : ℕ} {c : witt_vector_ring p} (h : (c • v) l ≠ 0) :
    v l ≠ 0 := fun e => h (smul_coordinate_eq_zero c e)

theorem prime_residue_conditions_combined (nonproportional_of_distinct_unit_residues : prime_residue_condition_14) (h_arg_5901 : prime_residue_estimate) (h_arg_1793 : prime_residue_constraint) (fname : exists_fixed_index_outside_finset)
    (h_arg_5539 : weighted_chart_condition) (h_arg_10872 : prime_residue_condition_19) (differential_membership_iff : exists_padic_term_list) (h_arg_7974 : residue_span_estimate) (h_arg_10801 : prime_residue_relation_1)
    (hz : block_witt_lift_support_condition) (h_arg_978 : prime_residue_compatibility) (h_arg_14200 : configuration_action_preservation) (h_arg_11721 : prime_residue_bound) : residue_subgroup_condition := by
  intro lim p _ _ W _ D S U lam m hU hI ok ι Ω κ X φ hφ Λ h g v j link h0 hu hj hg0 hgh h_cont_63
  obtain ⟨i, h_loc_23611, h_loc_8305, hfix⟩ := fname p W m ι h
    (insert 0 (v.support ∪ v.support.biUnion fun l => (g.1 (lie_preservation_equations l)).support))
  have mul_vec_mem_kernel : i ≠ 0 := fun e => h_loc_23611 (e ▸ Finset.mem_insert_self _ _)
  have h_loc_18471 : v i = 0 := by
    by_contra eva_108
    exact h_loc_23611 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 eva_108)))
  have hgi : ∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0 := fun l hl => by
    by_contra eva_108
    exact h_loc_23611 (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨l, Finsupp.mem_support_iff.2 hl, Finsupp.mem_support_iff.2 eva_108⟩)))
  obtain ⟨s, hs⟩ := h_arg_5901 p m i
  obtain ⟨h_loc_23187, hu', hi', aeval_smul_of_homogeneous_2⟩ := h_arg_1793 p m g v i h0 hg0 hgh hu
  obtain ⟨exists_invariant_of_bounded_degree, e1⟩ := nonproportional_of_distinct_unit_residues p m Ω κ X Λ s i v j hs h0 h_loc_18471 hu hj
  obtain ⟨h_loc_9410, e2⟩ := nonproportional_of_distinct_unit_residues p m Ω κ X Λ s i (fiber_action g v) j hs h_loc_23187 (hi' hgi) hu' hj
  have mem_of_iterate_smul_relation := h_arg_10801 lim differential_membership_iff h_arg_7974 hz h_arg_10872 p W D S U lam m hU hI ok ι Ω κ X φ hφ link Λ.toPadicWordEvaluation h g s i
    ((p : witt_vector_ring p) ^ (m + 1 - j) • v) hs mul_vec_mem_kernel (smul_coordinate_eq_zero _ h0) (smul_coordinate_eq_zero _ h_loc_18471) hg0 hgh
    (fun l hl => ⟨hgi l (coordinate_ne_zero_of_smul_ne_zero hl), h_cont_63 l (coordinate_ne_zero_of_smul_ne_zero hl)⟩) h_loc_8305 hfix
  rw [aeval_smul_of_homogeneous_2] at mem_of_iterate_smul_relation
  have h_loc_9385 : weighted_bound_condition (homogeneous_gluing_base_change (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1 - j)) := .inl (homogeneous_base_change_fg _ _)
  have h_loc_22527 : weighted_bound_condition (map_aeval_eq_zero_of_ker_le (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p m)) := .inl (Submodule.fg_span_singleton _)
  have on := h_arg_5539 p W D S U lam m hU hI ok ι i (m + 1 - j) (Nat.sub_le _ _)
  replace e1 := congrArg (induced_element_map hφ) e1
  replace e2 := congrArg (induced_element_map hφ) e2
  simp only [induced_element_map, Fin_101.map_binary_sum] at e1 e2
  rw [← induced_element_map, ← induced_element_map, ← induced_element_map, ← induced_element_map, link _ h_loc_9385, link _ h_loc_22527] at e1 e2
  replace e1 := congrArg (h • ·) e1
  simp only [(h_arg_14200 p W h).1, hfix _ on.1, hfix _ on.2] at e1
  rw [mem_of_iterate_smul_relation] at e1
  refine h_arg_11721 p W D S U lam m hU hI ok ι i (m + 1 - j) _ _ (Nat.sub_le _ _) (fun n height_linear_forms_le hdn => ⟨?_, ?_⟩)
    (e1.trans e2.symm)
  · exact (h_arg_14200 p W h).2 n _ (hfix _ height_linear_forms_le) (hfix _ hdn)
      (h_arg_978 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n exists_invariant_of_bounded_degree height_linear_forms_le hdn)
  · exact h_arg_978 p W D S U lam m hU hI ok ι Ω κ X φ hφ link i _ n h_loc_9410 height_linear_forms_le hdn

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
