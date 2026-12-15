module
public import P.PolynomialDataOfCore_M03898
public import P.RatFuncDerivationSelf_M67968

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K] [Mie_100 k K]

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_indexed_bivariate {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) (a : Fin (n + 1) × Fin (n - 1)) :
    ((∑ b, t b • indexed_bivariate_polynomial k n b).coeff a.2.val).coeff a.1.val = t a := by
  simp only [finsetSum_coeff, coeff_smul, indexed_bivariate_polynomial, coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    by_cases h2 : b.2.val = a.2.val
    · have h1 : b.1.val ≠ a.1.val := fun h1 => hb (Prod.ext (Fin.ext h1) (Fin.ext h2))
      simp only [h2, ↓reduceIte, coeff_monomial, h1, mul_zero]
    · simp [h2]
  · simp

omit [IsAlgClosed k] [CharZero k] in
private theorem coeff_sum_bivariate_eq_zero {n : ℕ} (t : Fin (n + 1) × Fin (n - 1) → k) {m : ℕ}
    (hm : n - 1 ≤ m) : (∑ b, t b • indexed_bivariate_polynomial k n b).coeff m = 0 := by
  simp only [finsetSum_coeff, coeff_smul, indexed_bivariate_polynomial, coeff_monomial]
  refine Finset.sum_eq_zero fun b _ => ?_
  have : b.2.val ≠ m := by have := b.2.2; omega
  simp [this]

theorem PlaneFunctionFieldPresentation.coefficients_zero_of_scalar_extension_dvd {x y : K} {G : k[X][Y]} {n : ℕ} (h : PlaneFunctionFieldPresentation x y G)
    (hn : G.natDegree = n) (t : Fin (n + 1) × Fin (n - 1) → k)
    (ht : G ∣ ∑ a, t a • scalar_extension_ternary G (derivative G) (indexed_bivariate_polynomial k n a)) : t = 0 := by
  set u := ∑ a, t a • indexed_bivariate_polynomial k n a with hu
  have hpos : 0 < n := hn ▸ h.nat_degree_pos_of_irreducible_dvd_monic
  have hsep : valuation_tuple_condition k x := valuation_tuple_of_transcendental_generator h.transcendental h.adjoin_eq_top_of_consecutive_orders
    (by rw [← h.natDegree_eq, hn]; exact Nat.cast_ne_zero.2 hpos.ne')
  have hgy : aevalAeval x y (derivative G) ≠ 0 := h.derivative_ne_zero_iff.2 hsep
  set d := rat_func_derivation k x
  have exists_normalized_moment_derivative : d x = 1 := rat_func_derivation_self_1 hsep
  have has_matrix_derivative_at_ratio : d ≠ 0 := fun e => by simp [e] at exists_normalized_moment_derivative
  have hD : ∀ v, aevalAeval x y (scalar_extension_combine G v) = aevalAeval x y (derivative G) * d (aevalAeval x y v) :=
    fun v => by
      have := implicit_polynomial_derivative_identity d h.aeval_eq_zero v
      rwa [exists_normalized_moment_derivative, mul_one] at this
  rw [← scalar_extension_sum_smul] at ht
  have hw := h.laurent_aeval_eq_zero_iff.2 ht
  simp only [scalar_extension_ternary, map_sub, map_mul, hD] at hw
  set gy := aevalAeval x y (derivative G)
  set e := aevalAeval x y u
  set f := e / gy
  have hef : e = f * gy := (div_mul_cancel₀ e hgy).symm
  have transformed_vector_eigenvalue : d f = 0 := by
    have hl : d e = d f * gy + f * d gy := by
      rw [hef, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    have h3 : gy ^ 3 * d f = 0 := by
      rw [hl] at hw
      rw [hef] at hw
      linear_combination hw
    exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hgy)
  obtain ⟨l, hl⟩ : f ∈ Set.range (algebraMap k K) := by
    by_contra hf
    exact shifted_factor_product_ne_zero has_matrix_derivative_at_ratio (transcendental_iff_not_mem_range.2 hf) transformed_vector_eigenvalue
  have hz : u - C (C l) * derivative G = 0 := by
    refine h.eq_zero_of_degree_lt_and_eval_zero ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_bivariate_eq_zero t (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
    · rw [map_sub, map_mul, aevalAeval_C, aeval_C, hl]
      exact sub_eq_zero.2 hef
  have hlo_200 : l = 0 := by
    have := congrArg (fun p => (p.coeff (n - 1)).coeff 0) hz
    simp only [coeff_sub, coeff_C_mul, coeff_derivative, hu, coeff_sum_bivariate_eq_zero t le_rfl,
      Nat.sub_add_cancel hpos] at this
    have hc : G.coeff n = 1 := hn ▸ h.monic.coeff_natDegree
    simpa [hc, Nat.cast_pred hpos, hpos.ne'] using this
  have hu0 : u = 0 := by simpa [hlo_200] using hz
  funext a
  rw [← coeff_sum_indexed_bivariate t a, ← hu, hu0]
  simp

end w_arith.scalar_extension_condition_1
