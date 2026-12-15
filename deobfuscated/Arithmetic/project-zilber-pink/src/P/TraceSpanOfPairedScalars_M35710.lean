import P.AnalyticLocalSection_M20876

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace finite_scale_index.holds_after_finite_extension
open SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

section
variable {g : TranslatedThresholdFamily} {d e : Type}

private def germ_action (γ : GermExpressionBound g) (x : conjugate_point_condition g d e) : conjugate_point_condition g d e := (x.1, exists_rational_matrix_polynomials γ x.2)

private lemma germ_action_one (blo_104 : analytic_coordinate_action_laws) (x : conjugate_point_condition g d e) : germ_action 1 x = x := by
  simp only [germ_action, exists_rational_matrix_polynomials, (blo_104 g x.2.1).1]

private lemma germ_action_mul (blo_104 : analytic_coordinate_action_laws) (γ' γ : GermExpressionBound g) (x : conjugate_point_condition g d e)
    (hx : projective_chart_valuation_estimate γ x.2.1) : germ_action (γ' * γ) x = germ_action γ' (germ_action γ x) := by
  simp only [germ_action, exists_rational_matrix_polynomials, ((blo_104 g x.2.1).2 γ hx).2.2.2 γ' |>.2]

variable [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)} {Γ : Subgroup (GermExpressionBound g)}

private lemma continuous_on_germ_action (blo_104 : analytic_coordinate_action_laws) (hS : InvariantPrincipalOpenData h S Γ) {γ : GermExpressionBound g} (hγ : γ ∈ Γ) :
    ContinuousOn (germ_action γ) S := by
  intro x hx
  have ha : ContinuousAt (act_on_analytic_coordinates γ) x.2.1 :=
    ((blo_104 g x.2.1).2 γ ((hS.mem x hx).2 γ hγ)).1.continuousAt
  have hc : ContinuousAt (fun y : conjugate_point_condition g d e => (y.1, (act_on_analytic_coordinates γ y.2.1, y.2.2))) x :=
    continuousAt_fst.prodMk ((ha.comp (f := fun y : conjugate_point_condition g d e => y.2.1) (by fun_prop)).prodMk
      (by fun_prop))
  exact hc.continuousWithinAt

private lemma germ_action_preserves_connected_component (blo_104 : analytic_coordinate_action_laws) (hS : InvariantPrincipalOpenData h S Γ) {p : conjugate_point_condition g d e} {γ : GermExpressionBound g}
    (hγ : γ ∈ Γ) {x : conjugate_point_condition g d e} (hx : x ∈ connectedComponentIn S p)
    (hγx : germ_action γ x ∈ connectedComponentIn S p) {y : conjugate_point_condition g d e}
    (hy : y ∈ connectedComponentIn S p) : germ_action γ y ∈ connectedComponentIn S p := by
  have hsub : germ_action γ '' connectedComponentIn S p ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hS.der_100 γ hγ z (connectedComponentIn_subset S p hz)
  have hpre : IsPreconnected (germ_action γ '' connectedComponentIn S p) :=
    isPreconnected_connectedComponentIn.image _
      ((continuous_on_germ_action blo_104 hS hγ).mono (connectedComponentIn_subset S p))
  have := hpre.subset_connectedComponentIn (Set.mem_image_of_mem _ hx) hsub
  rw [← connectedComponentIn_eq hγx] at this
  exact this (Set.mem_image_of_mem _ hy)

private def trace_span_of_paired_scalars (blo_104 : analytic_coordinate_action_laws) (hS : InvariantPrincipalOpenData h S Γ) (p : conjugate_point_condition g d e) (hp : p ∈ S) : Subgroup (GermExpressionBound g) where
  carrier := {γ | γ ∈ Γ ∧ ∀ y ∈ connectedComponentIn S p, germ_action γ y ∈ connectedComponentIn S p}
  one_mem' := ⟨Γ.one_mem, fun y hy => by rwa [germ_action_one blo_104]⟩
  mul_mem' := by
    intro a b h_loc_16329 h_exists_139
    obtain ⟨ha, h_mem_1968⟩ := h_loc_16329
    obtain ⟨hb, h_loc_3918⟩ := h_exists_139
    refine ⟨Γ.mul_mem ha hb, fun y hy => ?_⟩
    rw [germ_action_mul blo_104 a b y ((hS.mem y (connectedComponentIn_subset S p hy)).2 b hb)]
    exact h_mem_1968 _ (h_loc_3918 y hy)
  inv_mem' := by
    intro a h_loc_16329
    obtain ⟨ha, h_mem_1968⟩ := h_loc_16329
    have h_lt_457 := mem_connectedComponentIn hp
    have hlo_120 : germ_action a⁻¹ (germ_action a p) = p := by
      rw [← germ_action_mul blo_104 a⁻¹ a p ((hS.mem p hp).2 a ha), inv_mul_cancel, germ_action_one blo_104]
    refine ⟨Γ.inv_mem ha, fun y hy => ?_⟩
    exact germ_action_preserves_connected_component blo_104 hS (Γ.inv_mem ha) (h_mem_1968 p h_lt_457) (by rw [hlo_120]; exact h_lt_457) hy

private lemma analytic_on_graph (blo_104 : analytic_coordinate_action_laws) (hS : InvariantPrincipalOpenData h S Γ) {γ : GermExpressionBound g} (hγ : γ ∈ Γ)
    {σ : (d → ℂ) → EquivariantFiltrationFamily g e} {D : Set (d → ℂ)} (hσ : AnalyticOnNhd ℂ σ D)
    (h_loc_10511 : ∀ w ∈ D, (w, σ w) ∈ S) : AnalyticOnNhd ℂ (fun w => exists_rational_matrix_polynomials γ (σ w)) D := by
  intro w hw
  have hA : AnalyticAt ℂ (act_on_analytic_coordinates γ) (σ w).1 := ((blo_104 g (σ w).1).2 γ ((hS.mem _ (h_loc_10511 w hw)).2 γ hγ)).1
  show AnalyticAt ℂ (fun w => (act_on_analytic_coordinates γ (σ w).1, (σ w).2)) w
  have h1 : AnalyticAt ℂ (fun w => (σ w).1) w :=
    AnalyticAt.comp (g := fun q : EquivariantFiltrationFamily g e => q.1) analyticAt_fst (hσ w hw)
  have h2 : AnalyticAt ℂ (fun w => (σ w).2) w :=
    AnalyticAt.comp (g := fun q : EquivariantFiltrationFamily g e => q.2) analyticAt_snd (hσ w hw)
  exact (AnalyticAt.comp (g := act_on_analytic_coordinates γ) (f := fun w => (σ w).1) (x := w) hA h1).prod h2

private lemma analytic_ball_germ_action (blo_104 : analytic_coordinate_action_laws) (hS : InvariantPrincipalOpenData h S Γ) {p : conjugate_point_condition g d e} {γ : GermExpressionBound g}
    (hγ : γ ∈ Γ) {σ : (d → ℂ) → EquivariantFiltrationFamily g e} {wei_121 : d → ℂ} {r : ℝ}
    (hσ : AnalyticOnNhd ℂ σ (ball wei_121 r)) (h_loc_10511 : ∀ w ∈ ball wei_121 r, (w, σ w) ∈ S)
    {tez_100 : d → ℂ} (hw1 : tez_100 ∈ ball wei_121 r) (h1 : (tez_100, exists_rational_matrix_polynomials γ (σ tez_100)) ∈ connectedComponentIn S p) :
    ∀ w ∈ ball wei_121 r, (w, exists_rational_matrix_polynomials γ (σ w)) ∈ connectedComponentIn S p := by
  have hcont : ContinuousOn (fun w => germ_action γ (w, σ w)) (ball wei_121 r) :=
    (continuous_on_germ_action blo_104 hS hγ).comp (continuousOn_id.prodMk hσ.continuousOn) h_loc_10511
  have hsub : (fun w => germ_action γ (w, σ w)) '' ball wei_121 r ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    exact hS.der_100 γ hγ _ (h_loc_10511 w hw)
  have := ((convex_ball wei_121 r).isPreconnected.image _ hcont).subset_connectedComponentIn
    (Set.mem_image_of_mem _ hw1) hsub
  have h_loc_21736 : germ_action γ (tez_100, σ tez_100) ∈ connectedComponentIn S p := h1
  rw [← connectedComponentIn_eq h_loc_21736] at this
  exact fun w hw => this (Set.mem_image_of_mem _ hw)

end

theorem analytic_neighborhood_condition_holds : differential_extension_of_lie_comparison := by
  intro blo_104 g d e _ _ h S Γ hS p hp
  classical
  refine ⟨trace_span_of_paired_scalars blo_104 hS p hp, fun γ hγ => hγ.1, ?_⟩
  have hCS := connectedComponentIn_subset S p
  refine ⟨hS.ne, fun x hx => ⟨(hS.mem x (hCS hx)).1, fun γ hγ => (hS.mem x (hCS hx)).2 γ hγ.1⟩,
    fun γ hγ x hx => hγ.2 x hx, ?_, fun x hx => ?_⟩
  · intro wei_121 hw0
    obtain ⟨r, hr, 𝓑, hfin, h_loc_2874, hcov⟩ := hS.loc wei_121 hw0
    let good : ((d → ℂ) → EquivariantFiltrationFamily g e) → Prop := fun σ =>
      ∃ γ ∈ Γ, ∃ w ∈ ball wei_121 r, (w, exists_rational_matrix_polynomials γ (σ w)) ∈ connectedComponentIn S p
    let pick : ((d → ℂ) → EquivariantFiltrationFamily g e) → GermExpressionBound g := fun σ => if hg : good σ then hg.choose else 1
    have h_mem_2091 : ∀ σ, good σ → pick σ ∈ Γ ∧
        ∃ w ∈ ball wei_121 r, (w, exists_rational_matrix_polynomials (pick σ) (σ w)) ∈ connectedComponentIn S p := by
      intro σ hg
      have hpe : pick σ = hg.choose := dite_eq_left_of_eq_true (eq_true hg)
      rw [hpe]
      exact hg.choose_spec
    refine ⟨r, hr, (fun σ w => exists_rational_matrix_polynomials (pick σ) (σ w)) '' {σ | σ ∈ 𝓑 ∧ good σ},
      (hfin.subset fun σ hσ => hσ.1).image _, ?_, ?_⟩
    · rintro _ ⟨σ, ⟨h_arg_4643, hg⟩, rfl⟩
      obtain ⟨hγ, tez_100, hw1, h1⟩ := h_mem_2091 σ hg
      exact ⟨analytic_on_graph blo_104 hS hγ (h_loc_2874 σ h_arg_4643).1 (h_loc_2874 σ h_arg_4643).2,
        analytic_ball_germ_action blo_104 hS hγ (h_loc_2874 σ h_arg_4643).1 (h_loc_2874 σ h_arg_4643).2 hw1 h1⟩
    · intro q hq tangent_size_one_of_height_axioms
      obtain ⟨γ, hγ, σ, h_arg_4643, h_arg_8451⟩ := hcov q (hCS hq) tangent_size_one_of_height_axioms
      have hg : good σ := ⟨γ, hγ, q.1, tangent_size_one_of_height_axioms, by rw [← h_arg_8451]; exact hq⟩
      obtain ⟨h_loc_14981, tez_100, hw1, h1⟩ := h_mem_2091 σ hg
      have h_loc_1276 := analytic_ball_germ_action blo_104 hS h_loc_14981 (h_loc_2874 σ h_arg_4643).1 (h_loc_2874 σ h_arg_4643).2 hw1 h1
      have hden : projective_chart_valuation_estimate (pick σ) (σ q.1).1 :=
        (hS.mem _ ((h_loc_2874 σ h_arg_4643).2 q.1 tangent_size_one_of_height_axioms)).2 _ h_loc_14981
      have homogeneous_component_mem_move : germ_action (γ * (pick σ)⁻¹) (q.1, exists_rational_matrix_polynomials (pick σ) (σ q.1)) = q := by
        have := germ_action_mul blo_104 (γ * (pick σ)⁻¹) (pick σ) (q.1, σ q.1) hden
        rw [inv_mul_cancel_right] at this
        show germ_action _ (germ_action (pick σ) (q.1, σ q.1)) = q
        rw [← this]
        exact Prod.ext rfl h_arg_8451.symm
      have hδ : γ * (pick σ)⁻¹ ∈ Γ := Γ.mul_mem hγ (Γ.inv_mem h_loc_14981)
      refine ⟨γ * (pick σ)⁻¹, ⟨hδ, fun y hy => germ_action_preserves_connected_component blo_104 hS hδ (h_loc_1276 q.1 tangent_size_one_of_height_axioms)
        (by rw [homogeneous_component_mem_move]; exact hq) hy⟩, _, ⟨σ, ⟨h_arg_4643, hg⟩, rfl⟩, (congrArg Prod.snd homogeneous_component_mem_move).symm⟩
  · obtain ⟨W, hW, hinj⟩ := hS.inj x (hCS hx)
    exact ⟨W, hW, hinj.mono (Set.inter_subset_inter_left _ hCS)⟩

end finite_scale_index.holds_after_finite_extension
