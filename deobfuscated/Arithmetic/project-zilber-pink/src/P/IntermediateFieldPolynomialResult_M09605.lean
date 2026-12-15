import Mathlib
import P.ThetaDivisionTowerConstant_M61274
import P.ExistsCountableCompatibleExtension_M87864
import P.FiniteTypeOfOpenFiberPoint_M90807
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C.IntegralFieldExtensions

open Polynomial

noncomputable section

theorem countable_cm_points : {x : ℂ | IsCM_1 x}.Countable := by
  have hsub : {x : ℂ | IsCM_1 x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      modular_function '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have exists_weighted_homogeneous_monic_relation : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at exists_weighted_homogeneous_monic_relation; simp at exists_weighted_homogeneous_monic_relation
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem eval_diagonal_eq_eval_eval (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem field_polynomial_of_matrix (differential_compatibility_5 : EllipticFunctionArithmetic.J.coefficient_bound_polynomial_matrix_condition) (h_le_6234 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) : finite_self_polynomial_relation_locus := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := differential_compatibility_5 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ complex_polynomial_relation N x x := fun x => by
    rw [eval_diagonal_eq_eval_eval]; exact hΦ x x
  have h_ne_zero_999 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | IsCM_1 x} := fun x _ =>
      (h_le_6234 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv countable_cm_points
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot h_ne_zero_999).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem field_condition_of_integral_finset (hfin : finite_self_polynomial_relation_locus) (integral_finset : exists_dvd_of_box_dimension) (hst : intermediate_field_polynomial_property_2) : cubic_derivative_difference_identity := by
  intro N hN x hx
  by_contra hq
  have trace_bound_of_entry_bounds : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | complex_polynomial_relation N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := integral_finset ℚ x trace_bound_of_entry_bounds m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem pair_matrix_of_field_conditions (hfin : finite_self_polynomial_relation_locus) (h_loc_20689 : galois_integral_coordinate) : pair_indexed_matrix := by
  intro A B hA hU m
  obtain ⟨κ, hκ, h_mem_588⟩ := h_loc_20689 B
  obtain ⟨c, hc, hF⟩ := h_mem_588 A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨commute_adjoin_of_commute_pow, hq, exists_weighted_homogeneous_monic_relation⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, h_le_6503, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) commute_adjoin_of_commute_pow
  rw [IntermediateField.adjoin.finrank hint] at h_le_6503
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := h_le_6503.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end EllipticFunctionArithmetic.C.IntegralFieldExtensions

namespace EllipticFunctionArithmetic.C

theorem intermediate_field_polynomial_result : finite_self_polynomial_relation_locus := IntegralFieldExtensions.field_polynomial_of_matrix EllipticFunctionArithmetic.J.elliptic_polynomial_identity_1 EllipticFunctionArithmetic.J.polynomial_matrix_of_modular_independence

theorem field_condition_of_polynomial_extension (h : intermediate_field_polynomial_property_2) : cubic_derivative_difference_identity := IntegralFieldExtensions.field_condition_of_integral_finset intermediate_field_polynomial_result exists_box_divisor_of_rational_span h

theorem field_property_of_intermediate_field_bound (h : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) : cubic_derivative_difference_identity := field_condition_of_polynomial_extension (polynomial_condition_of_field_bound h)

theorem integral_intermediate_field_estimate : intermediate_field_and_weierstrass_of_box := fun differential_compatibility_5 h_le_6234 continuous_matrix_eq integral_finset =>
  ⟨IntegralFieldExtensions.field_polynomial_of_matrix differential_compatibility_5 h_le_6234,
    IntegralFieldExtensions.field_condition_of_integral_finset (IntegralFieldExtensions.field_polynomial_of_matrix differential_compatibility_5 h_le_6234) integral_finset (polynomial_condition_of_field_bound continuous_matrix_eq)⟩

theorem pair_matrix_of_galois_coordinate (h : galois_integral_coordinate) : pair_indexed_matrix := IntegralFieldExtensions.pair_matrix_of_field_conditions intermediate_field_polynomial_result h

theorem integral_polynomial_relation_5 : field_polynomial_degree_condition := fun hfin h_loc_20689 => IntegralFieldExtensions.pair_matrix_of_field_conditions hfin h_loc_20689

end EllipticFunctionArithmetic.C
