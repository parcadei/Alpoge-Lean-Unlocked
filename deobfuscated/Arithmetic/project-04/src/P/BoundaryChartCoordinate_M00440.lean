import P.ModelLiftingPrinciples_M51216

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open _root_.w_arith.PolynomialLinearAlgebra_1.Order

private theorem invariant_covering_mono {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : IsInvariantCoveringOn G π Ω) (h_mem_2487 : Ω' ⊆ Ω) : IsInvariantCoveringOn G π Ω' where
  covering := h.covering.mono h_mem_2487
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (h_mem_2487 hx)
  trans z z' hz h_loc_20426 := h.trans z z' (h_mem_2487 hz) h_loc_20426

private theorem meromorphic_domain_punctured_nhds {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (meromorphic_domain e r) ∧ meromorphic_domain e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem meromorphic_factor_at_zero (β : Option ℂ) (e : ℕ) : MeromorphicAt (meromorphic_factor β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem boundary_chart_coordinate {X : Type} [TopologicalSpace X] {C C' : BoundaryClosedFlags X 1} (hp : C'.p = C.p)
    (h_mem_2487 : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h_loc_5964 : C'.boundary_chart_condition β e σ r) (i : Fin k) : C.matrix_orbit_condition (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := h_loc_5964
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := meromorphic_domain_punctured_nhds he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), h_mem_2487 (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (meromorphic_factor_at_zero (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem meromorphic_covering_criterion : lattice_residue_condition := by
  intro exists_bihomogeneous_coordinates comparison_condition_13 shrink continuous_measure_eq X Z G T _ _ _ _ _ _ C π c s ψ L hC h_loc_7585 h_linIndep_17 hc hψ hL hs h_exists_78 h_exists_154
  have hB : {t | ¬boundary_section_condition C π s (field_range_le_of_ratios_generate t)}.Finite := comparison_condition_13 X Z G C π s L hC h_loc_7585 hL hs h_exists_78
  obtain ⟨Δ', commuting_matrix_polynomial_relation, -, h_loc_3113⟩ := shrink X C _ hC hB
  set C' : BoundaryClosedFlags X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬boundary_section_condition C π s (field_range_le_of_ratios_generate t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', h_le_2137⟩ := h_loc_3113 L hL
  obtain ⟨hψ', h_loc_3860⟩ := h_loc_3113 ψ hψ
  have hcont : ∀ φ, C'.IsMeromorphicUnitAtCusp φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((exists_bihomogeneous_coordinates.germ_control_of_bounded_norm 1 X C' commuting_matrix_polynomial_relation).2.2.2.2.2.2.2.2 φ hφ).1
  have hlo_122 : BoundaryBundleData G C' π c s L := by
    refine ⟨commuting_matrix_polynomial_relation, invariant_covering_mono h_loc_7585 hsub, h_linIndep_17, hc, ?_, hcont L hL', ?_⟩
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
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have h_loc_12630 : ∀ i, has_equivariant_lift G π (σ i) (TranslatedFrame c (-a i)) := fun i =>
    h_exists_154 (σ i) (a i) (boundary_chart_coordinate (C := C) (C' := C') rfl hsub h_loc_5964 i) (ha i)
  have h_loc_20429 : C'.boundary_control L (C'.residue_degree_eq_finrank_of_surjective L) := ((exists_bihomogeneous_coordinates.degree X C' commuting_matrix_polynomial_relation).2.2.2.2 L hL').1
  have hbound := continuous_measure_eq X Z G T C' π c s L (C'.residue_degree_eq_finrank_of_surjective L) k β e σ r₀ (fun i => -a i) hlo_122 h_loc_20429 h_loc_5964 h_loc_12630
  have h_loc_2922 : C'.residue_degree_eq_finrank_of_surjective ψ = -∑ i, a i :=
    (exists_bihomogeneous_coordinates.degree X C' commuting_matrix_polynomial_relation).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← h_loc_3860, ← h_le_2137, h_loc_2922]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
