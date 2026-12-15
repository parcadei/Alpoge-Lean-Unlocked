import Mathlib
import P.AnalyticLocalSection_M21610

set_option autoImplicit false
namespace SiegelGeometry

open Filter Topology

private lemma eq_zero_of_eventually_zero_1 {m : ℕ} {D : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    (hD : IsOpen D) (hc : Convex ℝ D) (hf : DifferentiableOn ℂ f D) {w : Fin m → ℂ} (hw : w ∈ D)
    (h0 : ∀ᶠ x in 𝓝 w, f x = 0) {w' : Fin m → ℂ} (hw' : w' ∈ D) : f w' = 0 := by
  set v := w' - w
  set γ : ℂ → (Fin m → ℂ) := fun t => w + t • v with hγ
  have h_loc_1431 : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  set S := γ ⁻¹' D with hS
  have hSo : IsOpen S := hD.preimage h_loc_1431
  have coefficient_linear_map_3 : IsLinearMap ℝ (fun t : ℂ => t • v) :=
    ⟨fun a b => add_smul a b v, fun c t => smul_assoc c t v⟩
  have hSc : Convex ℝ S := (hc.translate_preimage_right w).is_linear_preimage coefficient_linear_map_3
  have h_loc_19071 : (0 : ℂ) ∈ S := by simpa [hS, hγ] using hw
  have h_loc_20897 : (1 : ℂ) ∈ S := by simpa [hS, hγ, v] using hw'
  have hgd : DifferentiableOn ℂ (f ∘ γ) S :=
    hf.comp ((differentiable_const _).add (differentiable_id.smul_const v)).differentiableOn
      (fun t ht => ht)
  have exi_115 : (f ∘ γ) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto γ (𝓝 0) (𝓝 w) := by simpa [hγ] using h_loc_1431.tendsto 0
    exact ht.eventually h0
  have := (hgd.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hSc.isPreconnected h_loc_19071 exi_115 h_loc_20897
  simpa [hγ, v] using this

theorem weierstrass_derivative_independence : derivative_independence := by
  intro m D f hD hc hf
  refine ⟨fun w hw h0 w' hw' => eq_zero_of_eventually_zero_1 hD hc hf hw h0 hw', ?_⟩
  intro f' hf' height_bound_prod
  by_cases h : ∀ w ∈ D, f w = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨w₀, hw₀, eva_108⟩ := h
  have hcont : ContinuousAt f w₀ := (hf.differentiableAt (hD.mem_nhds hw₀)).continuousAt
  have h0 : ∀ᶠ x in 𝓝 w₀, f' x = 0 := by
    filter_upwards [hcont.eventually_ne eva_108, hD.mem_nhds hw₀] with x hx hxD
    exact (mul_eq_zero.mp (height_bound_prod x hxD)).resolve_left hx
  exact Or.inr fun w' hw' => eq_zero_of_eventually_zero_1 hD hc hf' hw₀ h0 hw'

end SiegelGeometry
