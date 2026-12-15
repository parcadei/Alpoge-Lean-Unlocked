import Mathlib
import P.RootPairingTrichotomy_M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace SiegelGeometry.holds_for_admissible_forms

theorem continuous_analytic_bound_holds : continuous_analytic_bound := by
  intro g d e _ _ h S Γ hS g' X φ c hφ hinv hcov
  classical
  obtain ⟨wei_121, hw0⟩ : ∃ wei_121 : d → ℂ, MvPolynomial.eval wei_121 h ≠ 0 := by
    by_contra szp_100
    push Not at szp_100
    exact hS.ne (MvPolynomial.funext fun x => by simp [szp_100 x])
  obtain ⟨r, hr, 𝓑, hfin, h_loc_2874, hcover⟩ := hS.loc wei_121 hw0
  have hopen : IsOpen {w : d → ℂ | MvPolynomial.eval w h ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  obtain ⟨ε, hε, h_arg_5556⟩ := Metric.isOpen_iff.1 hopen wei_121 hw0
  set B : Set (d → ℂ) := ball wei_121 (min r ε)
  have h_subset_119 : B ⊆ ball wei_121 r := ball_subset_ball (min_le_left _ _)
  have h_ne_zero_85 : ∀ w ∈ B, MvPolynomial.eval w h ≠ 0 := fun w hw =>
    h_arg_5556 (ball_subset_ball (min_le_right _ _) hw)
  have h_loc_490 : IsOpen B := isOpen_ball
  have h_exists_12 : B.Nonempty := ⟨wei_121, mem_ball_self (lt_min hr hε)⟩
  have hcont : ∀ σ ∈ 𝓑, ∀ w ∈ B, ContinuousAt (fun y => φ (X.pr (σ y).1)) w := by
    intro σ hσ w hw
    have hp : (w, σ w) ∈ S := (h_loc_2874 σ hσ).2 w (h_subset_119 hw)
    obtain ⟨h_arg_6273, h_arg_5605⟩ := X.ana_103 _ hp
    have h_cont_80 : ContinuousAt σ w := ((h_loc_2874 σ hσ).1 w (h_subset_119 hw)).continuousAt
    have h2 : ContinuousAt (fun y => (σ y).1) w := continuous_fst.continuousAt.comp h_cont_80
    have h1 : ContinuousAt (fun y => X.pr (σ y).1) w :=
      ContinuousAt.comp (f := fun y => (σ y).1) h_arg_6273.continuousAt h2
    have hmaps : ∀ᶠ y in 𝓝 w, X.pr (σ y).1 ∈ weight_submonoid g' := by
      filter_upwards [h_loc_490.mem_nhds hw] with y hy
      exact (X.ana_103 _ ((h_loc_2874 σ hσ).2 y (h_subset_119 hy))).2
    exact (hφ _ h_arg_5605).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h1, hmaps⟩)
  let A : ((d → ℂ) → EquivariantFiltrationFamily g e) → Set (d → ℂ) := fun σ => {w | w ∈ B ∧ φ (X.pr (σ w).1) = c}
  have h_exists_62 : ∀ w ∈ B, ∃ σ ∈ 𝓑, w ∈ A σ := by
    intro w hw
    obtain ⟨q, hq, hqc⟩ := hcov w (h_ne_zero_85 w hw)
    obtain ⟨γ, hγ, σ, hσ, h_loc_13256⟩ := hcover (w, q) hq (h_subset_119 hw)
    refine ⟨σ, hσ, hw, ?_⟩
    have hp : (w, σ w) ∈ S := (h_loc_2874 σ hσ).2 w (h_subset_119 hw)
    have h_loc_16349 : X.pr (act_on_analytic_coordinates γ (σ w).1) = act_on_analytic_coordinates (X.π ⟨γ, hγ⟩) (X.pr (σ w).1) :=
      X.modular_action_equivariance ⟨γ, hγ⟩ (w, σ w) hp
    have tangent_size_one_of_height_axioms : q.1 = act_on_analytic_coordinates γ (σ w).1 := by
      change q = exists_rational_matrix_polynomials γ (σ w) at h_loc_13256
      rw [h_loc_13256]
      rfl
    rw [tangent_size_one_of_height_axioms, h_loc_16349, hinv _ _ (X.ana_103 _ hp).2] at hqc
    exact hqc
  have : Finite 𝓑 := hfin.to_subtype
  let F : Option 𝓑 → Set (d → ℂ) := fun o => o.elim Bᶜ fun σ => closure (A σ.1)
  have hFc : ∀ o, IsClosed (F o) := by
    rintro (_ | σ)
    · exact h_loc_490.isClosed_compl
    · exact isClosed_closure
  have h_loc_24323 : ⋃ o, F o = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ B
    · obtain ⟨σ, hσ, h_lt_62⟩ := h_exists_62 w hw
      exact Set.mem_iUnion.2 ⟨some ⟨σ, hσ⟩, subset_closure h_lt_62⟩
    · exact Set.mem_iUnion.2 ⟨none, hw⟩
  obtain ⟨x, hxB, hxI⟩ := (dense_iUnion_interior_of_closed hFc h_loc_24323).inter_open_nonempty B h_loc_490 h_exists_12
  obtain ⟨o, hxo⟩ := Set.mem_iUnion.1 hxI
  rcases o with _ | ⟨σ, hσ⟩
  · exact absurd hxB (interior_subset hxo)
  · refine ⟨x, σ, (h_loc_2874 σ hσ).1 x (h_subset_119 hxB), ?_⟩
    have hV : interior (closure (A σ)) ∩ B ∈ 𝓝 x :=
      (isOpen_interior.inter h_loc_490).mem_nhds ⟨hxo, hxB⟩
    filter_upwards [hV] with w hw
    refine ⟨(h_loc_2874 σ hσ).2 w (h_subset_119 hw.2), ?_⟩
    have nonvanishing_on_closed_ball_of_frequently := mem_closure_image (hcont σ hσ w hw.2) (interior_subset hw.1)
    have h_loc_2541 : (fun y => φ (X.pr (σ y).1)) '' A σ ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy.2
    simpa [closure_singleton] using closure_mono h_loc_2541 nonvanishing_on_closed_ball_of_frequently

end SiegelGeometry.holds_for_admissible_forms
