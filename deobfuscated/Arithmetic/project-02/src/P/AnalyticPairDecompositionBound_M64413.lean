import P.PlaneInterpolationBound_M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {g k d : ℕ}

theorem analytic_pair_decomposition_bound (pf : differential_extension_condition_3) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → FixedPairDecomposition ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ (C s).theta_value_entry_nonvanishing) (a : Fin k → ℂ) :
    ∃ u : ℂ → GaloisEquivariantPlaneData k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, plane_coordinate_condition (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (monic_of_monic_specializations (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (monic_of_monic_specializations (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.polynomial_subalgebra_restriction (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).card_mul_error_le) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (monic_of_monic_specializations (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [separable_iff_discr_ne_zero] using hs
    exact (separable_iff_discr_ne_zero _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem differentiable_laurent_family (cl : Bou_101) (admissible_polynomial_family_estimate : differential_field_hypothesis) (pf : differential_extension_condition_3) (sp : torus_action_condition) (eventually_one_le_weighted_norm_sq : CompactDomainData)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → FixedPairDecomposition ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).card_mul_error_le = (C 0).card_mul_error_le ∧ (C s).theta_value_entry_nonvanishing) (hb : ¬ (C 0).CoprimeTripleSequence) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : GaloisEquivariantPlaneData k d} (wed_100 : plane_coordinate_condition (C s₀) α α' v)
    (hsep : (monic_of_monic_specializations v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → GaloisEquivariantPlaneData k d), AnalyticAt ℂ u 0 ∧ ¬ GaloisEquivariantPlaneData.analytic_curve_condition_1 u ∧
      (∀ s ∈ ball (0 : ℂ) r, plane_coordinate_condition (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (monic_of_monic_specializations (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (admissible_polynomial_family_estimate.2 _ g (admissible_polynomial_family_estimate.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := exists_plane_coordinates cl pf (hC s₀ hs₀).2 hk hg' hd
  have eva_108 : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v wed_100).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero eva_108 hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, mat_106, hs⟩ := analytic_pair_decomposition_bound pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, mat_106, hs s₀ hs₀ ((hQ₁ a 0 _ (mat_106 s₀ hs₀)).2 ha.1)⟩
  refine eventually_one_le_weighted_norm_sq g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact mat_106 s hs φ f hφ (hf.trans (shift_zero_eq_value _ _).symm)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
