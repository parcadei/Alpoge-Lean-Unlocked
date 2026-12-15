import P.ModelLiftingPrinciples_M40020

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.Order
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem invariant_covering_on_of_univ {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : IsInvariantCoveringOn G π univ) (Ω : Set X) : IsInvariantCoveringOn G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem separated_basis_of_boundary_compatible {X : Type} [TopologicalSpace X] {d : ℕ} (C : BoundaryClosedFlags X 1) (y : X → Space_1 (d + 2))
    (hy : C.boundary_flag_compatible y) : C.SeparatedBasisData (exists_bounded_degree_map y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem meromorphic_continuation_criterion : core_conclusion_1 := by
  intro exists_bihomogeneous_coordinates meromorphic_log_condition comparison_condition_13 shrink regularity_condition d A X Z _ _ _ C y π ι s L hC hy positive_matrix_family_data hL hs h_exists_78
  have h_loc_7585 : ∀ Ω, IsInvariantCoveringOn A.G π Ω := invariant_covering_on_of_univ positive_matrix_family_data.1
  have hB : {t | ¬boundary_section_condition C π s (field_range_le_of_ratios_generate t)}.Finite := comparison_condition_13 X Z A.G C π s L hC (h_loc_7585 _) hL hs h_exists_78
  obtain ⟨Δ', commuting_matrix_polynomial_relation, orbit_height, h_loc_3113⟩ := shrink X C _ hC hB
  set C' : BoundaryClosedFlags X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬boundary_section_condition C π s (field_range_le_of_ratios_generate t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have h_loc_18165 : C.IsMeromorphicUnitAtCusp (exists_bounded_degree_map y) := Submodule.subset_span (separated_basis_of_boundary_compatible C y hy)
  obtain ⟨hL', h_le_2137⟩ := h_loc_3113 L hL
  obtain ⟨h_arg_14655, h_arg_10401⟩ := h_loc_3113 _ h_loc_18165
  have hcont : ∀ φ, C'.IsMeromorphicUnitAtCusp φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((exists_bihomogeneous_coordinates.germ_control_of_bounded_norm 1 X C' commuting_matrix_polynomial_relation).2.2.2.2.2.2.2.2 φ hφ).1
  have hlo_122 : BoundaryBundleData A.G C' π A.c s L := by
    refine ⟨commuting_matrix_polynomial_relation, h_loc_7585 _, A.norm_data, A.map_int_smul, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : boundary_section_condition C π s (field_range_le_of_ratios_generate (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have exists_ad_nilpotent_eigenvector_of_row_pairings : C.p x = field_range_le_of_ratios_generate (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, exists_ad_nilpotent_eigenvector_of_row_pairings⟩
  obtain ⟨k, β, e, σ, r₀, h_loc_5964⟩ := exists_bihomogeneous_coordinates.level_seven_fiber_relations X C' commuting_matrix_polynomial_relation
  have hE := exists_bihomogeneous_coordinates.meromorphic_differential_condition_2 X C' k β e σ r₀ commuting_matrix_polynomial_relation h_loc_5964
  choose a ha using fun i => hE.2.2.2.1 (exists_bounded_degree_map y) i h_arg_14655
  have h_loc_21134 : ∀ i, equivariant_lift_bound A.G π A.c (σ i) (-a i) := by
    intro i
    have h_loc_23375 : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (orbit_height _ (hy.2.2 j)).1).mp (orbit_height _ (hy.2.2 j)) i
    have key := meromorphic_log_condition d A (y ∘ σ i) (a i) h_loc_23375
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold equivariant_lift_bound at key ⊢
    filter_upwards [key] with r hr γ hγ h_mem_16 g hg
    refine hr (ι ∘ γ) (positive_matrix_family_data.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [positive_matrix_family_data.2.2.2, h_mem_16 θ hθ]
    · simp only [Function.comp]
      rw [hg, positive_matrix_family_data.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have h_loc_20429 : C'.boundary_control L (C'.residue_degree_eq_finrank_of_surjective L) := ((exists_bihomogeneous_coordinates.degree X C' commuting_matrix_polynomial_relation).2.2.2.2 L hL').1
  have hbound := regularity_condition X Z A.G A.T C' π A.c s L (C'.residue_degree_eq_finrank_of_surjective L) k β e σ r₀ (fun i => -a i) hlo_122 h_loc_20429
    h_loc_5964 h_loc_21134
  have h_loc_14521 : C'.residue_degree_eq_finrank_of_surjective (exists_bounded_degree_map y) = -∑ i, a i :=
    (exists_bihomogeneous_coordinates.degree X C' commuting_matrix_polynomial_relation).1 _ _ (hE.2.2.2.2.1 (exists_bounded_degree_map y) a (hcont _ h_arg_14655) ha)
  rw [← h_arg_10401, ← h_le_2137, h_loc_14521]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end w_arith.PolynomialLinearAlgebra_1.Order
