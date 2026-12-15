import Mathlib
import P.HomogeneousIdealVanishesSmul_M92753
import P.AnalyticMatrixGermRelation_M48577
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem complex_matrix_continuity : analytic_family_condition_3 := by
  intro analytic_criterion analytic_finite_family G m _ U f hsep v wed_100 hinj
  obtain ⟨ψ, hψ, h1, -⟩ := analytic_finite_family _ (fun y p => U.x y (f p)) v
    (analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.ana_103 v wed_100) _) hinj
  obtain ⟨N, hN, h_loc_4955, h_le_8635⟩ := _root_.eventually_nhds_iff.1 h1
  obtain ⟨K, hK1, hK2, h_loc_1336⟩ := U.proper _ (isCompact_closedBall (U.x v) 1)
  have hO : IsOpen {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, act_on_analytic_coordinates γ y ∈ N} := isOpen_iff_mem_nhds.2 fun y ⟨hy, γ, hγ, h⟩ =>
    Filter.Eventually.and (U.isOpen.mem_nhds hy)
      ((((analytic_criterion G y).2 γ (U.valuation_compatibility_holds_2 γ hγ y hy)).1.continuousAt.eventually (h_loc_4955.mem_nhds h)).mono fun _ h => ⟨γ, hγ, h⟩)
  have hc := ((hK2.diff hO).image_of_continuousOn (U.ana_103.continuousOn.mono fun _ h => hK1 h.1)).isClosed
  refine ⟨ψ, hψ, hN v h_le_8635, ?_⟩
  filter_upwards [closedBall_mem_nhds (U.x v) one_pos, hc.isOpen_compl.mem_nhds (by
    rintro ⟨y, hy, h⟩
    obtain ⟨γ, hγ, h2⟩ := hsep y (hK1 hy.1) v wed_100 h
    exact hy.2 ⟨hK1 hy.1, γ, hγ, h2 ▸ h_le_8635⟩)]
  rintro _ h2 h3 ⟨y, hy, rfl⟩
  obtain ⟨γ, hγ, h4⟩ := h_loc_1336 y hy h2
  obtain ⟨h5, δ, hδ, abv_100⟩ : act_on_analytic_coordinates γ y ∈ {y | y ∈ U.Ω ∧ ∃ γ ∈ U.Γ, act_on_analytic_coordinates γ y ∈ N} :=
    by_contra fun h => h3 ⟨_, ⟨h4, h⟩, (U.der_100 γ hγ y hy).2⟩
  rw [← (U.der_100 γ hγ y hy).2, ← (U.der_100 δ hδ _ h5).2]
  exact congrArg U.x (hN _ abv_100)

end is_admissible_matrix.holds_for_admissible_forms
