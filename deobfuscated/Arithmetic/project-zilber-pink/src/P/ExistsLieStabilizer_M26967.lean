import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module

theorem exists_lie_stabilizer {n : ℕ} (L : IntegralLieBracket n) {R : Type} [Field R] (U : Submodule R (complex_coordinate_condition n R)) :
    ∃ N : Submodule R (complex_coordinate_condition n R), Lie.Sub L N ∧ ∀ z, z ∈ N ↔ ∀ x ∈ U, ad L R z *ᵥ x ∈ U :=
  ⟨⟨⟨⟨{z | ∀ x ∈ U, ad L R z *ᵥ x ∈ U}, fun a b x c => by
      rw [ad_add_3, add_mulVec]; exact add_mem (a x c) (b x c)⟩, fun x c => by
      rw [ad_zero_2, zero_mulVec]; exact zero_mem _⟩, fun t z a x c => by
      rw [ad_smul_of_comm_ring, smul_mulVec]; exact U.smul_mem t (a x c)⟩, fun z a w b x c =>
    (congrArg (· ∈ U) (eq_sub_of_add_eq (exists_section_derivative_matrix z w x).symm)).mpr (sub_mem (a _ (b x c)) (b _ (a x c))), fun _ => Iff.rfl⟩

theorem polynomial_continuity_of_trace_nondegenerate (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : F.small_range_lie_subspace_laws := by
  refine fun D U y => ⟨fun h => ⟨fun x a => ⟨a.1, h.2.1, sub_add_cancel x y ▸ add_mem a.2 h.2.2⟩, Nat.div_le_div_right
    (Submodule.finrank_mono (inf_le_inf_right _ (derivation_residue_set_le_iff.2 (sInf_le h.2)))), fun x a _ => ⟨a.1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨b, evr_100, blm_100⟩ := exists_geometric_bound_of_generators hc co h.1 a.1
    obtain ⟨N, exists_symplectic_action_with_shift, N2⟩ := exists_lie_stabilizer D.L (derivation_residue_set U)
    have s := lie_sub_of_sub h.2.1 y h.2.2
    have k := s _ ((N2 b).1 ((blm_100 N exists_symplectic_action_with_shift (exists_symplectic_action_with_shift y ((N2 y).2 s))).1 (sub_mem ((N2 x).2 (ad_mem_of_mem_derivation_residue a.2.2)) ((N2 y).2 s))) y h.2.2)
    rw [Lie.exists_integral_commutator_expansion, ad_mul_vec_eq_neg_swap b, mulVec_neg, ad_sq_eq_neg h.1 evr_100, neg_neg] at k
    exact (blm_100 _ (lie_sub_of_sub h.2.1) s).2 k
  obtain ⟨N, exists_symplectic_action_with_shift, N2⟩ := exists_lie_stabilizer D.L U
  have M := small_range_sequence_of_det h.1
  have m : D.subobject_of_weighted_submodule y ≤ N := sInf_le ⟨exists_symplectic_action_with_shift, mem_real_span_of_rational_duals.2 fun φ => (N2 _).2 fun x a => linear_map_ad_mul_vec φ y x ▸ mem_real_span_of_rational_duals.1 (h.2.2 x a) φ⟩
  have A : D.SmallRangeSequence (U ⊔ D.subobject_of_weighted_submodule y) y := ⟨h.1, fun x a z b => by
    obtain ⟨x, x1, x', deformed_anticommutator, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨z, map_zeta_ratio_inv_action, z', determinant_product_equations_of_fintype, rfl⟩ := Submodule.mem_sup.1 b
    rw [ad_add_3, add_mulVec, mulVec_add, mulVec_add, ← add_assoc, ad_mul_vec_eq_neg_swap x z']
    exact Submodule.add_mem_sup (add_mem (add_mem (h.2.1 x x1 z map_zeta_ratio_inv_action) (neg_mem ((N2 _).1 (m determinant_product_equations_of_fintype) x x1)))
      ((N2 _).1 (m deformed_anticommutator) z map_zeta_ratio_inv_action)) (M.2.1 x' deformed_anticommutator z' determinant_product_equations_of_fintype), derivation_residue_set_le_iff.2 le_sup_right M.2.2⟩
  have I := lie_subspace_compatible_inf h (lie_compatible_of_small_range M)
  have e := Submodule.finrank_sup_add_finrank_inf_eq (derivation_residue_set U ⊓ D.pp y) (derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y)
  rw [← inf_inf_distrib_right, ← derivation_residue_inf, le_antisymm (sup_le (inf_le_inf_right (D.pp y) (derivation_residue_set_le_iff.2 (le_sup_left (b := D.subobject_of_weighted_submodule y))))
    (inf_le_inf_right _ (derivation_residue_set_le_iff.2 le_sup_right))) fun w a => ?_, finrank_residue_inf_plane (lie_compatible_of_small_range A), finrank_residue_inf_plane I,
    finrank_residue_inf_plane h, finrank_residue_inf_plane (lie_compatible_of_small_range M), ← (count_le_succ_height_mul_pi D _ y I).2.2.2.2.2.2.1, IsHypersurfacePresentation.slice, map_inf_eq_inf, inf_inf_distrib_right] at e
  · exact ⟨A, by unfold IsHypersurfacePresentation.sd IsHypersurfacePresentation.slice; omega⟩
  obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (derivation_residue_sup.le a.1)
  rw [← neg_mem_iff, ← ad_sq_eq_neg h.1 a.2, mulVec_add, mulVec_add]
  exact Submodule.add_mem_sup ⟨ad_mem_of_mem_derivation_residue h.2.2 _ (ad_mem_of_mem_derivation_residue h.2.2 u u1), _, rfl⟩
    ⟨ad_mem_of_mem_derivation_residue (lie_compatible_of_small_range M).2.2 _ (ad_mem_of_mem_derivation_residue (lie_compatible_of_small_range M).2.2 v v1), _, rfl⟩

end finite_scale_index.L
