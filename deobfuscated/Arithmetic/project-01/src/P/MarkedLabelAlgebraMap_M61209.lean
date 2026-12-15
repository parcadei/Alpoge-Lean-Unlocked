import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.DetDenNeZero_M11879
import P.ArithmeticScaleBounds_M27417
import P.ExistsCountableCompatibleExtension_M87864

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassReduction

noncomputable section

theorem legendre_invariants (l : ℂ) :
    (residue_matrix_condition_6.MarkedLabel l).c₄ = 16 * (l ^ 2 - l + 1) ∧ (residue_matrix_condition_6.MarkedLabel l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  constructor
  · simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    ring
  · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
    ring

open Polynomial in
theorem elliptic_intermediate_field_estimate : EllipticFunctionArithmetic.G.exists_legendre_parameter_bounded_degree := by
  intro F hF x hx
  set modular_invariant_identity : F := ⟨x, hx⟩ with hxF
  set P : F[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C modular_invariant_identity * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hP
  set Q : ℂ[X] := C 256 * (X ^ 2 - X + 1) ^ 3 - C x * (X ^ 4 - 2 * X ^ 3 + X ^ 2) with hQ
  have hPQ : P.map (algebraMap F ℂ) = Q := by
    simp [hP, hQ, hxF]
    left
    rfl
  have exists_weighted_homogeneous_monic_relation : Q.natDegree = 6 := by rw [hQ]; compute_degree!
  have h_ne_zero_368 : Q ≠ 0 := by
    intro h; rw [h] at exists_weighted_homogeneous_monic_relation; simp at exists_weighted_homogeneous_monic_relation
  have h_loc_7783 : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree h_ne_zero_368, exists_weighted_homogeneous_monic_relation]; decide
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_root Q h_loc_7783
  have hl' : 256 * (l ^ 2 - l + 1) ^ 3 - x * (l ^ 4 - 2 * l ^ 3 + l ^ 2) = 0 := by
    simpa [hQ, IsRoot] using hl
  have hlo_200 : l ≠ 0 := by
    rintro rfl; norm_num at hl'
  have level_ne_one : l ≠ 1 := by
    rintro rfl; norm_num at hl'
  have hP0 : P ≠ 0 := by
    intro h; apply h_ne_zero_368; rw [← hPQ, h, Polynomial.map_zero]
  have h_loc_9456 : aeval l P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hPQ]; exact hl
  have hint : IsIntegral F l := (IsAlgebraic.isIntegral ⟨P, hP0, h_loc_9456⟩)
  have hPdeg : P.natDegree ≤ 6 := by rw [hP]; compute_degree
  have hfr : Module.finrank F (IntermediateField.adjoin F {l}) ≤ 6 := by
    rw [IntermediateField.adjoin.finrank hint]
    exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F l hP0 h_loc_9456)).trans hPdeg
  have h_loc_15643 : 0 < Module.finrank F (IntermediateField.adjoin F {l}) := by
    have : FiniteDimensional F (IntermediateField.adjoin F {l}) :=
      IntermediateField.adjoin.finiteDimensional hint
    exact Module.finrank_pos
  have hF0 : 0 < Module.finrank ℚ F := Module.finrank_pos
  have h_le_893 : Module.finrank ℚ ((IntermediateField.adjoin F {l}).restrictScalars ℚ) =
      Module.finrank ℚ F * Module.finrank F (IntermediateField.adjoin F {l}) := by
    rw [Module.finrank_mul_finrank ℚ F (IntermediateField.adjoin F {l})]
    rfl
  refine ⟨l, hlo_200, level_ne_one, ?_, (IntermediateField.adjoin F {l}).restrictScalars ℚ, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, hD⟩ := legendre_invariants l
    rw [h4, hD]
    have eva_108 : 16 * l ^ 2 * (l - 1) ^ 2 ≠ 0 := by
      have : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hlo_200)) (pow_ne_zero _ this)
    rw [div_eq_iff eva_108]
    linear_combination 16 * hl'
  · intro y hy
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {l}) (⟨y, hy⟩ : F)
  · rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self F l
  · exact Module.finite_of_finrank_pos (by rw [h_le_893]; positivity)
  · rw [h_le_893, mul_comm]
    exact Nat.mul_le_mul_right _ hfr


theorem marked_label_algebra_map {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (residue_matrix_condition_6.MarkedLabel l).map φ = residue_matrix_condition_6.MarkedLabel (φ l) := by
  simp only [residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq, WeierstrassCurve.map, map_zero, map_neg, map_add, map_one]

theorem marked_j_invariant_eq {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (residue_matrix_condition_6.MarkedLabel (φ l)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (φ l)).Δ = φ ((residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ) := by
  rw [← marked_label_algebra_map, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]

theorem exists_legendre_model_same_j {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K)
    (l' : AlgebraicClosure K) (h_loc_1720 : residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_point_condition_2 W l') :
    (residue_matrix_condition_6.MarkedLabel l').c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l').Δ =
      algebraMap K (AlgebraicClosure K) (W.c₄ ^ 3 / W.Δ) := by
  obtain ⟨IterateGrowthBounds, h_loc_14091⟩ := h_loc_1720
  have hu : (↑IterateGrowthBounds.u⁻¹ : AlgebraicClosure K) ≠ 0 := Units.ne_zero _
  rw [← h_loc_14091, WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_Δ,
    WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀,
    map_pow]
  rcases eq_or_ne (algebraMap K (AlgebraicClosure K) W.Δ) 0 with h | h
  · rw [h]; simp
  · field_simp

theorem elliptic_field_bound_of_intermediate_bound (h_loc_8091 : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) : EllipticFunctionArithmetic.G.weierstrass_condition_of_non_cm := by
  intro F hF l h_loc_16230 l' h_loc_1720 ι L h_loc_2947 β hβ
  by_contra eva_108
  have hβ' : β ∉ Set.range (Int.cast : ℤ → ℂ) := by
    rintro ⟨n, rfl⟩; exact eva_108 ⟨n, rfl⟩
  have commute_adjoin_of_commute_pow : EllipticFunctionArithmetic.IsCM_1 (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L) := (EllipticFunctionArithmetic.J.modular_integer_bound _).2 ⟨L, rfl, β, hβ', hβ⟩
  have hj : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = (ι.comp (algebraMap F (AlgebraicClosure F)))
      ((residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ) := by
    rw [EllipticFunctionArithmetic.J.elliptic_analytic_property.2.1 L (ι l') h_loc_2947, marked_j_invariant_eq, exists_legendre_model_same_j _ l' h_loc_1720]
    rfl
  have hx : ((residue_matrix_condition_6.MarkedLabel (l : ℂ)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (l : ℂ)).Δ) =
      algebraMap F ℂ ((residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ) := marked_j_invariant_eq (algebraMap F ℂ) l
  have : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.of_finite ℚ F
  obtain ⟨σ, hσ⟩ := EllipticFunctionArithmetic.C.elliptic_field_extension ℚ F ((ι.comp (algebraMap F (AlgebraicClosure F))).toRatAlgHom)
    (IsScalarTower.toAlgHom ℚ F ℂ)
  have h_loc_12867 : σ (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L) = (residue_matrix_condition_6.MarkedLabel (l : ℂ)).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel (l : ℂ)).Δ := by
    rw [hj, hx]
    exact congrArg (fun φ : F →ₐ[ℚ] ℂ => φ ((residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ)) hσ
  obtain ⟨N, hN2, hN⟩ := (EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence _).1 commute_adjoin_of_commute_pow
  have h2 := h_loc_8091 σ.toRingHom N _ _ hN
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at h2
  rw [h_loc_12867] at h2
  exact h_loc_16230 ((EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence _).2 ⟨N, hN2, h2⟩)

end

end EllipticFunctionArithmetic.G.WeierstrassReduction

namespace EllipticFunctionArithmetic.G

theorem intermediate_field_integer_bound_2 : exists_legendre_parameter_bounded_degree := WeierstrassReduction.elliptic_intermediate_field_estimate

theorem integer_bound_of_intermediate_field (h : intermediate_field_bound_predicate) : weierstrass_condition_of_non_cm := WeierstrassReduction.elliptic_field_bound_of_intermediate_bound h

end EllipticFunctionArithmetic.G
