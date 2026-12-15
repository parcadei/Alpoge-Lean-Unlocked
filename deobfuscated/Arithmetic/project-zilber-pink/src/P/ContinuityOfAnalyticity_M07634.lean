import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

theorem continuity_of_analyticity : analytic_continuity_of_valuation_and_differential := by
  intro dedekind_valuation finite_analytic_condition_5 g m d1 d2 _ _ _ U v1 C α ρ a hP R
  obtain ⟨u1, hu1⟩ := R.analytic_at_orbit_coordinates.ne
  have h_le_18 : α u1 ∈ C.W := hP.mem (R.sub hu1)
  let φ : invariant_forms_submodule g → right_index_finset g → ℂ := fun y p => U.x y (C.f p)
  have h_analytic_56 : AnalyticAt ℂ φ (α u1) :=
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (U.ana_103 (α u1) (C.sub h_le_18)) (C.f p)
  obtain ⟨ψ, h_arg_1994, hleft, hright⟩ := finite_analytic_condition_5 (right_index_finset g) φ (α u1) h_analytic_56 (C.exists_chart_for_parameter_fiber (α u1) h_le_18)
  have h_loc_13641 : ψ (φ (α u1)) = α u1 := hleft.self_of_nhds
  have hw1 : a u1 ∈ R.D := R.analytic_at_orbit_coordinates.maps hu1
  let coordinate_values : (d1 ⊕ d2 → ℂ) → right_index_finset g → ℂ := fun w p => R.ξ w (C.f p)
  have h_mem_1755 : ∀ w ∈ R.D, AnalyticAt ℂ coordinate_values w := fun w hw =>
    analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1 (R.analytic_xi w hw) (C.f p)
  have h_mem_2462 : ∀ u ∈ R.Δ, coordinate_values (a u) = φ (α u) := fun u hu => by
    funext p
    simp only [coordinate_values, φ, (R.val u hu).2.1]
  have h_analytic_13 : AnalyticOnNhd ℂ (fun w => (R.exists_congruent_lift_of_small_coordinates w).det) R.D :=
    ((dedekind_valuation ℂ _ R.D).2.2 _ R.exists_congruent_lift_of_small_coordinates R.cyclic_subspace_estimate).1
  have h_loc_11673 : (R.exists_congruent_lift_of_small_coordinates (a u1)).det ≠ 0 := by
    rw [(R.val u1 hu1).2.2, LocalSiegelChart.G, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ h_le_18).1)) (C.ne _ h_le_18).2
  let s : (d1 ⊕ d2 → ℂ) → invariant_forms_submodule g := fun w => ψ (coordinate_values w)
  have exi_115 : ∀ᶠ w in 𝓝 (a u1), w ∈ R.D ∧ AnalyticAt ℂ s w ∧ s w ∈ C.W ∧ (R.exists_congruent_lift_of_small_coordinates w).det ≠ 0 ∧
      ∀ p, U.x (s w) (C.f p) = R.ξ w (C.f p) := by
    have hT : Tendsto coordinate_values (𝓝 (a u1)) (𝓝 (φ (α u1))) := by
      have h := (h_mem_1755 _ hw1).continuousAt.tendsto
      rwa [h_mem_2462 u1 hu1] at h
    have hz : ∀ᶠ z in 𝓝 (φ (α u1)), AnalyticAt ℂ ψ z ∧ ψ z ∈ C.W ∧ φ (ψ z) = z :=
      h_arg_1994.eventually_analyticAt.and
        (Filter.Eventually.and (h_arg_1994.continuousAt.preimage_mem_nhds
          (by rw [h_loc_13641]; exact C.isOpen.mem_nhds h_le_18)) hright)
    filter_upwards [R.analytic_at_orbit_coordinates.is_open_1.mem_nhds hw1, hT.eventually hz,
      (h_analytic_13 _ hw1).continuousAt.eventually_ne h_loc_11673] with w h_mem_1693 hzw hd
    exact ⟨h_mem_1693, hzw.1.comp (h_mem_1755 w h_mem_1693), hzw.2.1, hd, fun p => congrFun hzw.2.2 p⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 exi_115
  have h_subset_66 : ball (a u1) r ⊆ R.D := fun w hw => (hball w hw).1
  obtain ⟨V, h_loc_1727, hVo, h_mem_39⟩ := _root_.mem_nhds_iff.1 hleft
  have hΔ₁ : IsOpen (R.Δ ∩ a ⁻¹' ball (a u1) r) :=
    R.analytic_at_orbit_coordinates.ana_103.continuousOn.isOpen_inter_preimage R.analytic_at_orbit_coordinates.isOpen isOpen_ball
  have h_loc_21985 : IsOpen ((R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V) :=
    ((hP.analytic_on_ball.continuousOn.mono R.sub).mono Set.inter_subset_left).isOpen_inter_preimage hΔ₁ hVo
  have h_subset_30 : (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V ⊆ R.Δ := fun u hu => hu.1.1
  exact ⟨{
    Δ := (R.Δ ∩ a ⁻¹' ball (a u1) r) ∩ α ⁻¹' V
    D := ball (a u1) r
    Q := R.Q
    σ := R.σ
    ξ := R.ξ
    exists_congruent_lift_of_small_coordinates := R.exists_congruent_lift_of_small_coordinates
    analytic_at_orbit_coordinates :=
      { is_open_1 := isOpen_ball
        conv := convex_ball _ _
        isOpen := h_loc_21985
        ne := ⟨u1, ⟨hu1, mem_ball_self hr⟩, h_mem_39⟩
        ana_103 := R.analytic_at_orbit_coordinates.ana_103.mono h_subset_30
        maps := fun u hu => hu.1.2
        ind := fun u hu => R.analytic_at_orbit_coordinates.ind u (h_subset_30 hu) }
    sub := h_subset_30.trans R.sub
    eventually_analytic_orbit_relation := fun u hu => R.eventually_analytic_orbit_relation u (h_subset_30 hu)
    analytic_sigma := R.analytic_sigma.mono h_subset_66
    analytic_xi := R.analytic_xi.mono h_subset_66
    cyclic_subspace_estimate := fun i j => (R.cyclic_subspace_estimate i j).mono h_subset_66
    analytic_polynomial_family_3 := fun p => by
      obtain ⟨P, hP0, h_loc_22298⟩ := R.analytic_polynomial_family_3 p
      exact ⟨P, hP0, fun w hw => h_loc_22298 w (h_subset_66 hw)⟩
    exists_polynomial_relations_of_integral := fun w hw => R.exists_polynomial_relations_of_integral w (h_subset_66 hw)
    val := fun u hu => R.val u (h_subset_30 hu)
    s := s
    effective_nullstellensatz_int := fun w hw => (hball w hw).2.1
    eventually_forall_mem_valuation_ring := fun w hw => ⟨(hball w hw).2.2.1, (hball w hw).2.2.2.1, (hball w hw).2.2.2.2⟩
    derivation_bound_of_polynomial_system := fun u hu => by
      show ψ (coordinate_values (a u)) = α u
      rw [h_mem_2462 u (h_subset_30 hu)]
      exact h_loc_1727 hu.2 }⟩

end finite_scale_index.holds_after_finite_extension
