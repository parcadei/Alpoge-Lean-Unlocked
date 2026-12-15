module
public import P.WeierstrassPeriodData_M22421
import P.CombinedArithmeticConditions_M53852
import P.ExistsOrientedPeriodPair_M90306
import P.ModularTorsionCoordinateFormula_M49610

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_injective_torsion_uniformization {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      modular_discriminant τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → modular_torsion_coordinate k p v τ = weierstrass_component k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, has_fderiv_at_im_of_has_deriv_at, he, hr, hx⟩ :=
    exists_oriented_period_pair weierstrass_condition_of_lseries serre_uniformity_question_holds (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, has_fderiv_at_im_of_has_deriv_at⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v wed_100 => ?_⟩
  · rw [modular_discriminant_eq_invariant_ratio combined_arithmetic_conditions.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := modular_torsion_coordinate_formula p Λ τ rfl v
    have hP : Λ.weierstrassP (torsion_representative p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v wed_100, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change modular_torsion_coordinate 0 p v τ = weierstrass_component 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [weierstrass_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change modular_torsion_coordinate 1 p v τ = weierstrass_component 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [weierstrass_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change modular_torsion_coordinate 2 p v τ = weierstrass_component 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [weierstrass_component, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end Corollaries_1.SubspaceDegree
