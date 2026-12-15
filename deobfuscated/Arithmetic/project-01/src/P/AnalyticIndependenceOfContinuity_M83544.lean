import Mathlib
import P.EquivariantCoordinateAlgebra_M59757
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix

theorem analytic_independence_of_continuity : analytic_rank_condition_3 := by
  intro hb hd g v wed_100 hy
  obtain ⟨y₀, hy₀⟩ := hy
  obtain ⟨h_loc_3150, h_mem_588⟩ := hb g
  let w : (coordinate_linear_map_2 g → ℚ) → (Fin g → ℂ) := fun y => lifted_complex_coordinate (sym v) fun i => (y i : ℂ)
  by_cases hs : Submodule.span ℂ (Set.range w) = ⊤
  · obtain ⟨b, hbs, hlo_136, hli⟩ := exists_linearIndependent ℂ (Set.range w)
    let B : Module.Basis b ℂ (Fin g → ℂ) := Module.Basis.mk hli (by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hlo_136, hs])
    let e : b ≃ Fin g := B.indexEquiv (Pi.basisFun ℂ (Fin g))
    have hmem : ∀ a : Fin g, ∃ y, w y = (e.symm a : Fin g → ℂ) := fun a => hbs (e.symm a).2
    choose y hyw using hmem
    refine ⟨y, ?_⟩
    have hcols : LinearIndependent ℂ (of fun j a => w (y a) j).col := by
      have : (of fun j a => w (y a) j).col = fun a => ((e.symm a : b) : Fin g → ℂ) := by
        funext a j
        simp [Matrix.col_apply, hyw]
      rw [this]
      exact hli.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).1
      (Matrix.linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero
  · exfalso
    obtain ⟨f, eq_zero_of_rat_mul_integral, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hs)
    have han : AnalyticOnNhd ℂ (fun y : coordinate_linear_map_2 g → ℂ => f (lifted_complex_coordinate (sym v) y)) Set.univ := by
      intro y _
      have hw : AnalyticAt ℂ (fun y : coordinate_linear_map_2 g → ℂ => lifted_complex_coordinate (sym v) y) y := by
        refine analyticAt_pi_iff.2 fun j => ?_
        exact ((h_mem_588 v wed_100 y).2.1 j).comp (AnalyticAt.prod analyticAt_const analyticAt_id)
      exact (LinearMap.toContinuousLinearMap f).analyticAt _ |>.comp hw
    have house_zero_2 := hd (coordinate_linear_map_2 g) _ han fun y => by
      exact hf (Submodule.subset_span ⟨y, rfl⟩)
    obtain ⟨t, ht⟩ : ∃ t, f t ≠ 0 := by
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 eq_zero_of_rat_mul_integral
      exact ⟨t, ht⟩
    let y₁ : coordinate_linear_map_2 g → ℂ := fun i => (y₀ i : ℂ)
    obtain ⟨κ, hκ, hshift⟩ := (h_mem_588 v wed_100 y₁).2.2.2 t
    have h1 := house_zero_2 (y₁ + fromRows (sym v) (1 : WittCoordinateLift g) *ᵥ t)
    have h2 := house_zero_2 y₁
    rw [hshift, map_smul, map_sub, map_smul, h2] at h1
    have hθ : period_point_functional (sym v) y₁ ≠ 0 := by rw [← h_loc_3150]; exact hy₀
    simp only [smul_eq_mul, zero_sub, mul_neg, neg_eq_zero] at h1
    exact mul_ne_zero hκ (mul_ne_zero hθ ht) h1

end SiegelGeometry.holds_for_admissible_forms
