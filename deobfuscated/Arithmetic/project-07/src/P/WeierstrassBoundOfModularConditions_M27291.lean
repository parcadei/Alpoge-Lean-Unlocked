module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666
public import P.ModularReductionOfValuation_M71939

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem weierstrass_bound_of_modular_conditions
    (h_mem_374 : modular_torsion_coordinate_invariance) (h_le_3977 : torsion_coordinate_fourier_expansion) (analytic_compatibility_1 : modular_torsion_square_and_cube) (h_loc_8291 : torsion_separation_and_pair_fourier_expansions)
    (h_loc_8905 : valuation_condition) (h_loc_3778 : polynomial_evaluation_valuation_condition) (h_mem_1851 : modular_discriminant_surj_and_orbit_fibers) (blo_104 : modular_value_eq_discriminant)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : WeierstrassLevelStructure F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : prime_lies_over w v) (h_le_5589 : finite_place_order v (6 * p : F) = 0)
    (hj : 0 ≤ finite_place_order v (jInv_1 W)) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
      w.valuation L (((P.e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 12 / algebraMap F L W.Δ ^ 2) = 1 := by
  set e₀ : Fin 2 → ZMod p := ![1, 0] with he₀
  set e₁ : Fin 2 → ZMod p := ![0, 1] with he₁
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h₀ : e₀ ≠ 0 := fun h => h1 (by simpa [he₀] using congrFun h 0)
  have h₁ : e₁ ≠ 0 := fun h => h1 (by simpa [he₁] using congrFun h 1)
  have h₀₁ : e₀ ≠ e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  have h_ne_34 : e₀ ≠ -e₁ := fun h => h1 (by simpa [he₀, he₁] using congrFun h 0)
  set X : (Fin 2 → ZMod p) → L := fun a => (P.e a).xRep 0 + algebraMap F L W.b₂ / 12 with hX
  set D : L := algebraMap F L W.Δ ^ 2 with hD
  have hD0 : w.valuation L D ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ((map_ne_zero _).2 hΔ))
  by_contra eva_108
  push Not at eva_108
  have hlt : ∀ a, a ≠ 0 → w.valuation L (X a ^ 12) < w.valuation L D := by
    intro a ha
    have h := lt_of_le_of_ne (modular_reduction_of_valuation h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp
      hζ P hwv h_le_5589 hj a ha) (eva_108 a ha)
    rw [map_div₀] at h
    calc w.valuation L (X a ^ 12)
        = w.valuation L (X a ^ 12) / w.valuation L D * w.valuation L D := by
          rw [div_mul_cancel₀ _ hD0]
      _ < 1 * w.valuation L D := mul_lt_mul_of_pos_right h (zero_lt_iff.2 hD0)
      _ = w.valuation L D := one_mul _
  have hU := elliptic_modular_valuation_result h_mem_374 h_le_3977 analytic_compatibility_1 h_loc_8291 h_loc_8905 h_loc_3778 h_mem_1851 blo_104 hΔ hp hζ P hwv h_le_5589 hj
    e₀ e₁ h₀ h₁ h₀₁ h_ne_34
  have hsub : (P.e e₀).xRep 0 - (P.e e₁).xRep 0 = X e₀ - X e₁ := by
    simp only [hX]; ring
  rw [hsub, map_div₀, div_eq_one_iff_eq hD0] at hU
  have hmax := Valuation.map_sub (w.valuation L) (X e₀) (X e₁)
  rw [map_pow] at hU
  rcases le_total (w.valuation L (X e₀)) (w.valuation L (X e₁)) with h | h
  · rw [max_eq_right h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₁ h₁) (not_lt.2 this)
  · rw [max_eq_left h] at hmax
    have := pow_le_pow_left' hmax 12
    rw [hU, ← map_pow] at this
    exact absurd (hlt e₀ h₀) (not_lt.2 this)

end Corollaries_1
