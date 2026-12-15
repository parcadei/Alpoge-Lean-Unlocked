import P.ExistsUniformAdjointResidualBound_M47487
import P.LinearDifferentialOperatorIdentity_M15770

set_option autoImplicit false
noncomputable section
open Complex
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_condition_of_radial_contraction_1 : smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → differential_continuity_condition_3 → differential_continuity_condition_5 := by
  intro ga _ dl n V _ _ _ G f τ y hτ hf
  let ap : E n → (E n →L[ℝ] V) →ₗ[ℂ] V := fun x => ⟨⟨fun L => L x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : (E n →L[ℝ] V) →ₗ[ℂ] V, ∀ f y, G.deriv_adjoint_exponential f y = D (fderiv ℝ f y) :=
    ⟨∑ j, (G.a j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) - I • ap (Pi.single j I))) +
      ∑ j, (G.b j).toLinearMap ∘ₗ ((1 / 2 : ℂ) • (ap (Pi.single j 1) + I • ap (Pi.single j I))), fun f y => by
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      rfl⟩
  rw [hD, hD]
  exact double_block_equiv.linear_differential_operator_identity D G.e G.Γ G.inner_monomial_action G.cyc G.fixed_point_1 G.gamma_intertwines (ga n V G).2.2.1
    (fun f y hf φ hφ => by simpa only [hD] using (dl n V G f y hf).2.2.2.2.2.2.2.2.2.1 φ hφ) hτ hf

end ProjectiveVarieties_1.centralizes_rational_vector
