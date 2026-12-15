import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.Equ_100
open Module
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)

abbrev exists_alg_equiv_of_fixed_values : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom

theorem matrix_action_eq_conjugation (z : ℂ) : exists_alg_equiv_of_fixed_values z = star z := rfl

theorem subspace_image_inverse (z : ℂ) : exists_alg_equiv_of_fixed_values (exists_alg_equiv_of_fixed_values z) = z := by simp

theorem trace_span_of_paired_scalars (K : Equ_100) : ∀ x ∈ K ⊔ K.map exists_alg_equiv_of_fixed_values, exists_alg_equiv_of_fixed_values x ∈ K ⊔ K.map exists_alg_equiv_of_fixed_values := by
  have h : (K ⊔ K.map exists_alg_equiv_of_fixed_values).map exists_alg_equiv_of_fixed_values ≤ K ⊔ K.map exists_alg_equiv_of_fixed_values := by
    rw [IntermediateField.map_sup]
    refine sup_le le_sup_right ?_
    intro y hy
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    obtain ⟨w, hw, rfl⟩ := (IntermediateField.mem_map _).1 hz
    rw [subspace_image_inverse]
    exact (le_sup_left : K ≤ K ⊔ K.map exists_alg_equiv_of_fixed_values) hw
  exact fun x hx => h ((IntermediateField.mem_map _).2 ⟨x, hx, rfl⟩)

theorem mem_theta_level_iff_fixes {k : Equ_100} {τ : RingAut ℂ} : τ ∈ ThetaLevelHypotheses k ↔ ∀ y ∈ k, τ y = y := by
  simp only [ThetaLevelHypotheses, mem_fixingSubgroup_iff, RingAut.smul_def, SetLike.mem_coe]

def eval_two_relation_of_algebraic_coefficients (k : Equ_100) (hk : ∀ x ∈ k, exists_alg_equiv_of_fixed_values x ∈ k) : ThetaLevelHypotheses k →* ThetaLevelHypotheses k where
  toFun σ := ⟨starRingAut.trans (σ.1.trans starRingAut), mem_theta_level_iff_fixes.2 fun y hy => by
    have h1 : star y ∈ k := hk y hy
    have h2 : σ.1 (star y) = star y := mem_theta_level_iff_fixes.1 σ.2 _ h1
    show star (σ.1 (star y)) = y
    rw [h2, star_star]⟩
  map_one' := Subtype.ext <| RingEquiv.ext fun z => by
    show star (star z) = z
    exact star_star z
  map_mul' σ τ := Subtype.ext <| RingEquiv.ext fun z => by
    show star (σ.1 (τ.1 (star z))) = star (σ.1 (star (star (τ.1 (star z)))))
    rw [star_star]

end TorsionPoints_1.P.Equ_100

open TorsionPoints_1.P.Equ_100 in
theorem TorsionPoints_1.P.exists_bounded_conjugate_fields : TorsionPoints_1.power_series_valuation_hypothesis := by
  intro k₁ k₂ h₁ h₂
  let K : SiegelGeometry.finite_place_chordal_distance_properties.Equ_100 := k₁ ⊔ k₂
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_sup k₁ k₂
  have : FiniteDimensional ℚ (K.map exists_alg_equiv_of_fixed_values) :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K exists_alg_equiv_of_fixed_values).toLinearEquiv
  have hm : Module.finrank ℚ (K.map exists_alg_equiv_of_fixed_values) = Module.finrank ℚ K :=
    (IntermediateField.equivMap K exists_alg_equiv_of_fixed_values).toLinearEquiv.finrank_eq.symm
  refine ⟨K ⊔ K.map exists_alg_equiv_of_fixed_values, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
    IntermediateField.finiteDimensional_sup _ _, ?_, eval_two_relation_of_algebraic_coefficients _ (trace_span_of_paired_scalars K), fun σ z => rfl⟩
  calc Module.finrank ℚ ↥(K ⊔ K.map exists_alg_equiv_of_fixed_values) ≤ Module.finrank ℚ K * Module.finrank ℚ (K.map exists_alg_equiv_of_fixed_values) :=
        IntermediateField.finrank_sup_le _ _
    _ = Module.finrank ℚ K ^ 2 := by rw [hm, sq]
    _ ≤ (Module.finrank ℚ k₁ * Module.finrank ℚ k₂) ^ 2 :=
        Nat.pow_le_pow_left (IntermediateField.finrank_sup_le k₁ k₂) 2
