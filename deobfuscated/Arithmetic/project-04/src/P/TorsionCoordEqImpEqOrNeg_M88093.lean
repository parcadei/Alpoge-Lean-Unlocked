module
public import P.MatrixFactor_M98314
public import P.MemMapRangeIffCoeffMem_M43686
public import P.ValuationConditionOfDedekind_M17096
public import P.ValuationPolynomialPropertyHolds_M60395
public import P.ModularPolynomialConditionHolds_M39187
public import P.ModularValuationConditionHolds_M09011
public import P.DedekindFieldConditionHolds_M22354

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime] {τ : ℍ}

omit [Fact p.Prime] in
private lemma torsion_value_eq_of_coord_eq (hj : modular_discriminant τ ≠ 0) (hj' : modular_discriminant τ ≠ 1728)
    {u v : Fin 2 → ZMod p} (h : modular_torsion_coordinate 0 p u τ = modular_torsion_coordinate 0 p v τ) :
    modular_torsion_value p u τ = modular_torsion_value p v τ := by
  have hL := modular_polynomial_condition_holds τ
  have hD0 : upper_half_plane_value τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, modular_value_1, h0, div_zero]
  have h_ne_zero_1047 : upper_half_plane_function τ ≠ 0 := by
    intro h0
    apply hj
    rw [← hL, modular_value_1, h0]
    simp
  have h_ne_zero_1250 : upper_half_plane_function_1 τ ≠ 0 := by
    intro h0
    apply hj'
    have e : upper_half_plane_value τ = upper_half_plane_function τ ^ 3 / 1728 := by
      rw [upper_half_plane_value, h0]
      ring
    rw [← hL, modular_value_1, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_ne_zero_1047)]
  simp only [modular_torsion_coordinate] at h
  have hc : upper_half_plane_function τ * upper_half_plane_function_1 τ / upper_half_plane_value τ ≠ 0 :=
    div_ne_zero (mul_ne_zero h_ne_zero_1047 h_ne_zero_1250) hD0
  refine mul_left_cancel₀ hc ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact h

theorem torsion_coord_eq_imp_eq_or_neg (hj : modular_discriminant τ ≠ 0) (hj' : modular_discriminant τ ≠ 1728) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (wed_100 : v ≠ 0) (h : modular_torsion_coordinate 0 p u τ = modular_torsion_coordinate 0 p v τ) : u = v ∨ u = -v := by
  have hX := torsion_value_eq_of_coord_eq hj hj' h
  by_contra eva_108
  rw [not_or] at eva_108
  exact ((modular_function_of_valuation (valuation_condition_of_dedekind dedekind_field_condition_holds)
    modular_valuation_condition_holds) p u v hu wed_100 eva_108.1 eva_108.2).1 τ hX

theorem exists_scalar_of_torsion_coordinate_eq (hp : 7 ≤ p) (hj : modular_discriminant τ ≠ 0) (hj' : modular_discriminant τ ≠ 1728)
    {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : M.det ≠ 0) (hM' : M'.det ≠ 0)
    (h : ∀ v, v ≠ 0 → modular_torsion_coordinate 0 p (M *ᵥ v) τ = modular_torsion_coordinate 0 p (M' *ᵥ v) τ) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ M = ε • M' := by
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
      M *ᵥ a = U *ᵥ (M' *ᵥ a) := by
    intro a
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    have h_lt_686 : M *ᵥ a ≠ 0 := fun h0 => hM (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    have h_ne_zero_1078 : M' *ᵥ a ≠ 0 := fun h0 => hM' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨a, ha, h0⟩)
    rcases torsion_coord_eq_imp_eq_or_neg hj hj' h_lt_686 h_ne_zero_1078 (h a ha) with e | e
    · exact ⟨1, by simp, by rw [e, one_mulVec]⟩
    · exact ⟨-1, by simp, by rw [e, neg_mulVec, one_mulVec]⟩
  obtain ⟨U, hU, hMU⟩ := valuation_polynomial_property_holds p _ M M' hp hcard exists_ad_nilpotent_eigenvector_of_row_pairings
  rcases Finset.mem_insert.1 hU with rfl | hU
  · exact ⟨1, Or.inl rfl, by rw [hMU, one_mul, one_smul]⟩
  · rw [Finset.mem_singleton] at hU
    subst hU
    exact ⟨-1, Or.inr rfl, by rw [hMU, neg_one_mul, neg_one_smul]⟩

end Corollaries_1.SubspaceDegree
