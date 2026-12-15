import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

private lemma analytic_coordinate_constant {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : has_polynomial_relation_on D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, exi_115⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v wed_100
    have := exi_115 v wed_100
    rw [residue_weighted_subobject, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem analytic_continuity_bound_holds : analytic_continuity_of_extension_comparison := by
  intro n1 continuity_condition_1 analytic_condition_3 finite_index_condition_51 g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, h_loc_25239⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, h_le_3964⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have h_loc_13558 : AnalyticOnNhd ℂ α D := h_loc_25239.mono (ball_subset_ball (min_le_left _ _))
  have h_loc_7224 : Set.MapsTo α D C.W := fun u hu => h_le_3964 (ball_subset_ball (min_le_right _ _) hu)
  have h_loc_19411 : IsOpen D := isOpen_ball
  have h_loc_14845 : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have h_mem_2552 : (0 : ℂ) ∈ D := mem_ball_self hρ
  have h_loc_14352 : D.Nonempty := ⟨0, h_mem_2552⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.ana_103.mono C.sub)) j
  have h_analytic_3 : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 h_loc_13558 p
  have h_analytic_1 : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp h_loc_13558 h_loc_7224
  let F : ℂ → right_index_finset g ⊕ right_index_finset g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact h_analytic_3 p
    · exact h_analytic_1 (C.f p)
  let linear_independent_and_pow_smul_mem_span : ℂ → coordinate_linear_map_2 g × coordinate_linear_map_2 g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => linear_independent_and_pow_smul_mem_span u e) D := by
    intro e u hu
    have hW := h_loc_7224 hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.analytic_on_nhd _ hW).comp (h_loc_13558 u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.extended_automorphy_subgroup (α u) e.1 e.2) u :=
      (C.analytic_domain e.1 e.2 _ (C.sub hW)).comp (h_loc_13558 u hu)
    have h_loc_24996 : (fun u => linear_independent_and_pow_smul_mem_span u e) = fun u => (C.μ (α u))⁻¹ * C.extended_automorphy_subgroup (α u) e.1 e.2 := by
      funext u
      simp [linear_independent_and_pow_smul_mem_span, LocalSiegelChart.G]
    rw [h_loc_24996]
    exact hμ.mul hG
  obtain ⟨s, h_arg_8119, h_loc_10311⟩ := (finite_index_condition_51 ℂ (right_index_finset g ⊕ right_index_finset g) D F).1 h_loc_14352
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have eva_108 : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [h_loc_19411.mem_nhds h_mem_2552] with u hu
      funext p
      exact analytic_coordinate_constant h_loc_14845 (h_analytic_3 p).continuousOn (h_loc_10311 (.inl p)) hu h_mem_2552
    · exact h.to_subtype
  obtain ⟨t, h_loc_23521, h_loc_24763⟩ := (finite_index_condition_51 ℂ (coordinate_linear_map_2 g × coordinate_linear_map_2 g) D linear_independent_and_pow_smul_mem_span).2 s (fun u (i : s) => F u i.1) h_arg_8119
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => linear_independent_and_pow_smul_mem_span u i.1),
    ⟨hρ, h_loc_13558, h_loc_7224, ?_, h_loc_23521, eva_108, fun p => h_loc_10311 (.inl p), ?_, fun i j => h_loc_24763 (i, j)⟩,
    (n1 s).2 D _ h_loc_14845 hFs h_arg_8119 0 h_mem_2552⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, hlo_118⟩, hR⟩ :=
      continuity_condition_1 (right_index_finset g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.exists_chart_for_parameter_fiber (hxW j).continuousOn (C.exists_polynomial_relation_of_etale j)
        (Set.image_subset_iff.2 h_loc_7224) (h_loc_14352.image α)
    exact analytic_condition_3 ℂ s (right_index_finset g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R h_loc_19411 h_loc_14845 (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), h_loc_10311 (.inr k)⟩) ⟨u0, hu0, hlo_118⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end finite_scale_index.holds_after_finite_extension
