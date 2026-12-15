module
public import P.PointsGaloisRelated_M48646
import P.HeightAlgebraMap_M65979

public section

namespace Corollaries_1.zilber_pink_conjecture_1.LinearRelations

open AbcStatement_1 Module Matrix Polynomial

private lemma two_torsion_vertical_relation {W : WeierstrassCurve Algebraic_1} {u v : Algebraic_1}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    2 * v + W.a₁ * u + W.a₃ = 0 := by
  rw [two_smul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some] at h2
  have hy := (WeierstrassCurve.Affine.Point.some.inj h2).2
  simp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

private lemma two_torsion_polynomial_is_root {W : WeierstrassCurve Algebraic_1} {u v : Algebraic_1}
    (hT : W.toAffine.Nonsingular u v) (h2 : 2 • (.some u v hT : W.toAffine.Point) = 0) :
    W.twoTorsionPolynomial.toPoly.IsRoot u :=
  WeierstrassCurve.Affine.Point.isRoot_twoTorsionPolynomial_of_add_self hT
    (by rwa [two_smul] at h2)

theorem weierstrass_torsion_criterion : weierstrass_torsion_condition := by
  intro hU h_loc_8485 h_loc_6057 h_loc_5159 h_arg_2286 h_arg_7366 F _ _ W p _ hΔ h_loc_15807 hp contains_special_linear_2
  have : IsAlgClosed Algebraic_1 := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ι⟩ : Nonempty (F →+* Algebraic_1) := inferInstance
  set h_le_8770 := W.map ι with h_analytic_53
  have h_ne_zero_962 : h_le_8770.Δ ≠ 0 := by rw [h_analytic_53, WeierstrassCurve.map_Δ]; exact (map_ne_zero ι).2 hΔ
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq h_le_8770.Δ (n := 12) (by norm_num)
  have prime_bound_le : δ ≠ 0 := by rintro rfl; exact h_ne_zero_962 (by rw [← hδ]; ring)
  have has_matrix_derivative_at_ratio : (δ : ℂ) ≠ 0 := (map_ne_zero (algebraMap Algebraic_1 ℂ)).2 prime_bound_le
  set satisfies_lie_constraints := h_le_8770.map (algebraMap Algebraic_1 ℂ) with h_le_4505
  have h_ne_zero_23 : satisfies_lie_constraints.Δ = (δ : ℂ) ^ 12 := by rw [h_le_4505, WeierstrassCurve.map_Δ, ← hδ, map_pow]; rfl
  have submodule_geometry_eq : satisfies_lie_constraints.c₄ = ((h_le_8770.c₄ : Algebraic_1) : ℂ) := by rw [h_le_4505, WeierstrassCurve.map_c₄]; rfl
  have h_le_2747 : satisfies_lie_constraints.c₆ = ((h_le_8770.c₆ : Algebraic_1) : ℂ) := by rw [h_le_4505, WeierstrassCurve.map_c₆]; rfl
  have hrel : 1728 * (δ : ℂ) ^ 12 = (h_le_8770.c₄ : ℂ) ^ 3 - (h_le_8770.c₆ : ℂ) ^ 2 := by
    rw [← h_ne_zero_23, ← submodule_geometry_eq, ← h_le_2747]; exact satisfies_lie_constraints.c_relation
  obtain ⟨L₀, h_lt_952⟩ := hU satisfies_lie_constraints (by rw [h_ne_zero_23]; exact pow_ne_zero _ has_matrix_derivative_at_ratio)
  set c : ℂ := (δ : ℂ) / 6 with hc
  have hc0 : c ≠ 0 := div_ne_zero has_matrix_derivative_at_ratio (by norm_num)
  obtain ⟨Λ₁, -, -, -, -, -, h_mem_2223, h_mem_1726⟩ := h_loc_8485 L₀ c hc0
  obtain ⟨Λ, h_loc_10644, -, -, -, hg₂, hg₃⟩ := h_loc_6057 Λ₁
  obtain ⟨L₀', hω₁, hω₂, h_loc_11548, hP', hD', h_loc_22989, h_loc_19834⟩ := h_loc_8485 Λ c⁻¹ (inv_ne_zero hc0)
  have h_loc_627 : Λ.g₂ = c⁻¹ ^ 4 * ((h_le_8770.c₄ : ℂ) / 12) := by rw [hg₂, h_mem_2223, h_lt_952.1, submodule_geometry_eq]
  have h_loc_17153 : Λ.g₃ = c⁻¹ ^ 6 * ((h_le_8770.c₆ : ℂ) / 216) := by rw [hg₃, h_mem_1726, h_lt_952.2, h_le_2747]
  have hper : is_period_pair satisfies_lie_constraints L₀' := by
    refine ⟨?_, ?_⟩
    · rw [h_loc_22989, h_loc_627, submodule_geometry_eq]; field_simp
    · rw [h_loc_19834, h_loc_17153, h_le_2747]; field_simp
  obtain ⟨e, x, y, he, hcov, hxy, h_loc_19729⟩ := h_arg_7366 h_le_8770 L₀' p h_ne_zero_962 (by omega) hper
  obtain ⟨K, A, h_arg_911, h_finite_71, h_arg_11586, hA, h_arg_10970⟩ := h_loc_5159 F ι W p e hp he hcov contains_special_linear_2
  have hf : h_le_8770.twoTorsionPolynomial.toPoly = W.twoTorsionPolynomial.toPoly.map ι := by
    simp [h_analytic_53, WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, map_ofNat]
  have h4 : h_le_8770.twoTorsionPolynomial.a ≠ 0 := by simp [WeierstrassCurve.twoTorsionPolynomial]
  have hcast : ∀ n : ℕ, ((n : Algebraic_1) : ℂ) = n := fun n => map_natCast (algebraMap Algebraic_1 ℂ) n
  have h_loc_19991 : δ ^ 12 ∈ K := by rw [hδ, h_analytic_53, WeierstrassCurve.map_Δ]; exact h_arg_911 _
  obtain ⟨L, hKL, h_finite_129, h_loc_20457, h_loc_4882, hroots⟩ := h_arg_2286 K δ h_le_8770.twoTorsionPolynomial.toPoly h_finite_71 h_loc_19991
    (Cubic.ne_zero_of_a_ne_zero h4) (Cubic.natDegree_of_a_ne_zero h4).le
    (fun i => by rw [hf, Polynomial.coeff_map]; exact h_arg_911 _)
  have h_loc_22596 : ∀ t, ι t ∈ L := fun t => hKL (h_arg_911 t)
  have : FiniteDimensional ℚ L := h_finite_129
  have hNF : NumberField L := ⟨⟩
  have h_mem_695 : 6 / δ ∈ L := div_mem (ofNat_mem L 6) h_loc_4882
  have h_mem_1854 : h_le_8770.c₄ ∈ L := by rw [h_analytic_53, WeierstrassCurve.map_c₄]; exact h_loc_22596 _
  have h_mem_1653 : h_le_8770.c₆ ∈ L := by rw [h_analytic_53, WeierstrassCurve.map_c₆]; exact h_loc_22596 _
  have hj : ι (jInv_1 W) = h_le_8770.c₄ ^ 3 / δ ^ 12 := by
    rw [hδ, h_analytic_53, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]; simp only [jInv_1, map_div₀, map_pow]
  refine ⟨L, hNF, ⟨ι (jInv_1 W), h_loc_22596 _⟩, Λ, A, by omega, ?_, h_loc_10644, ?_, hA, ?_⟩
  · let _ : Algebra F L := (ι.codRestrict L h_loc_22596).toAlgebra
    exact Corollaries_1.height_algebra_map (L := L) (jInv_1 W)
  · intro α hα
    refine h_loc_15807 ((algebraMap Algebraic_1 ℂ).comp ι) L₀' (by rw [← WeierstrassCurve.map_map]; exact hper)
      α fun ω hω => ?_
    rw [h_loc_11548] at hω ⊢
    rw [mul_left_comm]
    exact hα _ hω
  refine ⟨?_, ?_, ⟨⟨(6 / δ) ^ 4 * h_le_8770.c₄ / 12, div_mem (mul_mem (pow_mem h_mem_695 4) h_mem_1854) (ofNat_mem L 12)⟩,
    ⟨(6 / δ) ^ 6 * h_le_8770.c₆ / 216, div_mem (mul_mem (pow_mem h_mem_695 6) h_mem_1653) (ofNat_mem L 216)⟩, ?_, ?_⟩,
    fun h a => (6 / δ) ^ 2 * x h a, fun h a => (6 / δ) ^ 3 * y h a, ?_, ?_⟩
  · rw [h_loc_627, h_loc_17153]
    calc _ = (6 / (δ : ℂ)) ^ 12 * (((h_le_8770.c₄ : ℂ) ^ 3 - (h_le_8770.c₆ : ℂ) ^ 2) / 1728) := by rw [hc]; ring
      _ = 6 ^ 12 := by rw [← hrel]; field_simp
  · show ((ι (jInv_1 W) : Algebraic_1) : ℂ) * 108 ^ 3 = Λ.g₂ ^ 3
    rw [hj, h_loc_627, hc]
    push_cast
    field_simp
    ring
  · show (((6 / δ) ^ 4 * h_le_8770.c₄ / 12 : Algebraic_1) : ℂ) = Λ.g₂
    rw [h_loc_627, hc]; push_cast; rw [show ((6 : Algebraic_1) : ℂ) = 6 from hcast 6,
      show ((12 : Algebraic_1) : ℂ) = 12 from hcast 12]; field_simp
  · show (((6 / δ) ^ 6 * h_le_8770.c₆ / 216 : Algebraic_1) : ℂ) = Λ.g₃
    rw [h_loc_17153, hc]; push_cast; rw [show ((6 : Algebraic_1) : ℂ) = 6 from hcast 6,
      show ((216 : Algebraic_1) : ℂ) = 216 from hcast 216]; field_simp
  · intro h a
    have factorial_smul_divided_power : torsion_period_value L₀' h a = c⁻¹ * torsion_period_value Λ h a := by
      simp only [torsion_period_value, scaled_period_vector, hω₁, hω₂]; ring
    have hcc : c⁻¹⁻¹ * (c⁻¹ * torsion_period_value Λ h a) = torsion_period_value Λ h a := by field_simp
    obtain ⟨hx, hy⟩ := hxy h a
    rw [factorial_smul_divided_power, hP', hcc] at hx
    rw [factorial_smul_divided_power, hD', hcc] at hy
    constructor
    · push_cast; rw [hx, hc, show ((6 : Algebraic_1) : ℂ) = 6 from hcast 6]; field_simp
    · push_cast; rw [hy, hc, show ((6 : Algebraic_1) : ℂ) = 6 from hcast 6]; field_simp
  · intro σ hσ
    have hfσ : ∀ z ∈ L, σ z = z := (IntermediateField.mem_fixingSubgroup_iff L σ).1 hσ
    obtain ⟨g, hgA, hgU, hsend⟩ := h_arg_10970 σ (IntermediateField.fixingSubgroup_antitone hKL hσ)
    have h_loc_11551 : h_le_8770.map (σ : Algebraic_1 →+* Algebraic_1) = h_le_8770 := by
      rw [h_analytic_53, WeierstrassCurve.map_map]
      congr 1
      exact RingHom.ext fun t => hfσ _ (h_loc_22596 t)
    have h2 : ∀ (u v : Algebraic_1) (hT : h_le_8770.toAffine.Nonsingular u v),
        2 • (.some u v hT : h_le_8770.toAffine.Point) = 0 → σ u = u ∧ σ v = v := by
      intro u v hT polynomial_relation_iff
      have h_loc_15828 : u ∈ L := hroots u (two_torsion_polynomial_is_root hT polynomial_relation_iff)
      have wed_100 : v = -(h_le_8770.a₁ * u + h_le_8770.a₃) / 2 := by
        rw [eq_div_iff two_ne_zero]; linear_combination two_torsion_vertical_relation hT polynomial_relation_iff
      have ha₁ : h_le_8770.a₁ ∈ L := by rw [h_analytic_53, WeierstrassCurve.map_a₁]; exact h_loc_22596 _
      have ha₃ : h_le_8770.a₃ ∈ L := by rw [h_analytic_53, WeierstrassCurve.map_a₃]; exact h_loc_22596 _
      refine ⟨hfσ u h_loc_15828, hfσ v ?_⟩
      rw [wed_100]
      exact div_mem (neg_mem (add_mem (mul_mem ha₁ h_loc_15828) ha₃)) (ofNat_mem L 2)
    refine ⟨g, hgA, hgU, fun h a => ?_⟩
    obtain ⟨hx, hy⟩ := h_loc_19729 σ g h_loc_11551 h2 hsend h a
    exact ⟨by rw [map_mul, hfσ _ (pow_mem h_mem_695 2), hx], by rw [map_mul, hfσ _ (pow_mem h_mem_695 3), hy]⟩

end Corollaries_1.zilber_pink_conjecture_1.LinearRelations
