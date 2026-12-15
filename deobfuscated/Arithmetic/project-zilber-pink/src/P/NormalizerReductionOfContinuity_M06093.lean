import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module

theorem normalizer_reduction_of_continuity (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) : F.lie_normalizer_reduction_2 := by
  intro D
  have A : ∀ U y, D.lie_subspace_compatible U y → ∃ U₀ ≤ U, D.ultrafilter_bounded U₀ y ∧ D.analytic_sequence_of_auxiliary_hypotheses U₀ y = D.analytic_sequence_of_auxiliary_hypotheses U y := fun U y h => by
    obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set V ∧ ∀ U', D.Sub U' → derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set U' → V ≤ U' :=
      ⟨sInf {U' | D.Sub U' ∧ derivation_residue_set U ⊓ D.pp y ≤ derivation_residue_set U'}, sub_closed_under_infimum fun _ => And.left, fun x a => mem_residue_set_sinf.2 fun _ b => b.2 a,
        fun U' a b => sInf_le ⟨a, b⟩⟩
    have h4 := h3 U h.2.1 inf_le_left
    have h5 : D.lie_subspace_compatible V y := ⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩
    refine ⟨V, h4, ⟨h5, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩,
      Set.Subset.antisymm (fun x a => ⟨a.1, derivation_residue_set_le_iff.2 h4 a.2⟩) fun x a => ⟨a.1, ?_⟩⟩
    obtain ⟨b, evr_100, blm_100⟩ := exists_geometric_bound_of_generators hc co h.1 a.1
    exact (blm_100 _ (lie_sub_of_sub h1) (ad_mem_of_mem_derivation_residue h5.2.2)).2 (h2 ⟨(blm_100 _ (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2)).1 a.2, evr_100⟩)
  refine fun U y => ⟨A U y, fun t => ?_⟩
  have C : ∀ U' y', D.lie_subspace_compatible U' y' → D.analytic_sequence_of_auxiliary_hypotheses U y ⊆ D.analytic_sequence_of_auxiliary_hypotheses U' y' → U ≤ U' := fun U' y' h s => by
    have m := s ⟨t.1.1, (sub_self y).symm ▸ zero_mem _⟩
    have N := lie_subspace_compatible_inf t.1 ((polynomial_continuity_2 D U' y' h).1 y m).1
    have k := ((polynomial_continuity_2 D U y t.1).2.1 _ N fun x a => ⟨a.1, derivation_residue_inf.ge ⟨a.2, sub_sub_sub_cancel_right x y y' ▸
      sub_mem (s a).2 m.2⟩⟩).1
    exact t.2 U' h.2.1 ((Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (derivation_residue_set_le_iff.2 inf_le_left)) (by
      rw [finrank_residue_inf_plane t.1, finrank_residue_inf_plane N]; omega)).ge.trans (inf_le_left.trans (derivation_residue_set_le_iff.2 inf_le_right)))
  have d : D.aev_100 U ≤ U := Submodule.span_le.2 fun z ⟨x, a, x', b, e⟩ => e ▸ t.1.2.1 x a x' b
  refine ⟨fun x a => ?_, d.antisymm (t.2 _ (fun x a z b => Submodule.subset_span ⟨x, d a, z, d b, rfl⟩) fun w a => ?_), C⟩
  · obtain ⟨V, h1, h2, h3⟩ := A U x ((polynomial_continuity_2 D U y t.1).1 x a).1
    exact h1.antisymm (C V x h2.1 fun z b => h3.ge ⟨b.1, sub_sub_sub_cancel_right z x y ▸ sub_mem b.2 a.2⟩) ▸ h2
  · obtain ⟨c, c1, c2⟩ := (count_le_succ_height_mul_pi D U y t.1).2.2.1
    have v := ad_mem_of_mem_derivation_residue t.1.2.2 w a.1
    have e := mem_centralizer_iff_ad_mul_vec_eq_zero.1 c2 _ v
    rw [mulVec_sub, sub_eq_zero, ad_mul_vec_eq_neg_swap, ad_sq_eq_neg t.1.1 a.2, neg_neg] at e
    exact (congrArg (· ∈ derivation_residue_set (D.aev_100 U)) e).mpr
      (ad_mem_of_rational_generators (fun x a z b => by exact rational_cast_mem_real_span (Submodule.subset_span ⟨x, a, z, b, rfl⟩)) _ v c c1)

end finite_scale_index.L
