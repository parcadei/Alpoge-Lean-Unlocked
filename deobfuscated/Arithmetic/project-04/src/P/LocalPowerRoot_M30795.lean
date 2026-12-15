import Mathlib

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.DifferentiableOn_1

theorem local_power_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} (hm : 0 < m)
    {O : Set E} {h G : E → ℂ} (hO : IsOpen O) (hh : ContinuousOn h O) (hG : DifferentiableOn ℂ G O)
    (ten_101 : ∀ ξ ∈ O, h ξ ^ m = G ξ) (eva_108 : ∀ ξ ∈ O, G ξ ≠ 0) : DifferentiableOn ℂ h O := by
  intro ξ hξ
  have h_lt_825 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw₀ : h ξ ≠ 0 := by
    intro h0
    apply eva_108 ξ hξ
    rw [← ten_101 ξ hξ, h0, zero_pow hm.ne']
  have hd : HasStrictDerivAt (fun w : ℂ => w ^ m) ((m : ℂ) * h ξ ^ (m - 1)) (h ξ) := hasStrictDerivAt_pow m (h ξ)
  have has_matrix_derivative_at_ratio : (m : ℂ) * h ξ ^ (m - 1) ≠ 0 := mul_ne_zero h_lt_825 (pow_ne_zero _ hw₀)
  have hleft := hd.eventually_left_inverse has_matrix_derivative_at_ratio
  have hcont : ContinuousAt h ξ := hh.continuousAt (hO.mem_nhds hξ)
  have exi_115 : ∀ᶠ ζ in 𝓝 ξ, h ζ = (hd.localInverse _ _ _ has_matrix_derivative_at_ratio ∘ G) ζ := by
    filter_upwards [hcont.eventually hleft, hO.mem_nhds hξ] with ζ h1 h2
    rw [Function.comp_apply, ← ten_101 ζ h2]
    exact h1.symm
  have hgd : DifferentiableAt ℂ (hd.localInverse _ _ _ has_matrix_derivative_at_ratio) (G ξ) := by
    have := (hd.to_localInverse has_matrix_derivative_at_ratio).hasDerivAt.differentiableAt
    rwa [ten_101 ξ hξ] at this
  have h_loc_19712 : DifferentiableAt ℂ G ξ := (hG ξ hξ).differentiableAt (hO.mem_nhds hξ)
  exact ((hgd.comp ξ h_loc_19712).congr_of_eventuallyEq exi_115).differentiableWithinAt

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1.DifferentialIntegration.differential_continuity_condition_2.DifferentiableOn_1
