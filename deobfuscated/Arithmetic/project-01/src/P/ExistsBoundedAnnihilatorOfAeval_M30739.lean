import P.BoundedMono_M15703
set_option autoImplicit false

namespace ArithmeticPolynomials_5.C.PolynomialCoefficients_5
open MvPolynomial w_arith.V.EffectiveForm_1
open Fintype (card)

theorem exi_101 : ValuationDegreeRules where
  mono h := fun ⟨R, b, e⟩ => ⟨R, bounded_mono_3 h b, e⟩
  var t := ⟨X (.inl t), bounded_one_mv_polynomial_variable _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  par j := ⟨X (.inr j), bounded_one_mv_polynomial_variable _, fun _ _ _ => by rw [aeval_X]; rfl⟩
  one := ⟨1, bounded_one_1, fun _ _ _ => (map_one _).symm⟩
  sub := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R - R', bounded_sub_succ b b', fun Ω _ c => by rw [map_sub, ← e, ← e']⟩
  mul := fun ⟨R, b, e⟩ ⟨R', b', e'⟩ => ⟨R * R', bounded_mul_add_bounds b b', fun Ω _ c => by rw [map_mul, ← e, ← e']⟩
  pow k := fun ⟨R, b, e⟩ => ⟨R ^ k, bounded_pow_of_bounded b k, fun Ω _ c => by rw [map_pow, ← e]⟩
  sum h := by
    choose R b e using h
    exact ⟨∑ i, R i, (bounded_sum_and_prod_3 b).1, fun Ω _ c => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => e i Ω c⟩
  det h := by
    choose R b e using h
    exact ⟨(Matrix.of R).det, bounded_det b, fun Ω _ c => by
      rw [AlgHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun i j => e i j Ω c)⟩
  bind := fun {γ τ τ' g g' p q} ⟨R, b, e⟩ h => by
    choose Q d f using h
    refine ⟨aeval (Sum.elim Q fun j => X (.inr j)) R, bounded_mono_3 (le_of_eq (by ring)) (bounded_aeval (g' := g' + 1) b ?_), fun Ω _ c => ?_⟩
    · rintro (t | j)
      exacts [bounded_mono_3 (Nat.le_succ _) (d t), bounded_mono_3 (Nat.le_add_left _ _) (bounded_one_mv_polynomial_variable _)]
    · simp only [e, f]
      exact aeval_sum_elim_const c Q R
  exists_homogeneous_of_bounded_polynomial := fun {γ N e} j => by
    refine ⟨∑ μ, X (.inr (j μ)) * if ∑ i, (μ i : ℕ) = e then ∏ i, X (.inl i) ^ (μ i : ℕ) else 0,
      bounded_mono_3 ?_ (bounded_sum_and_prod_3 (g := 1 + (N + 1) * e) fun μ => bounded_mul_add_bounds (bounded_one_mv_polynomial_variable _) ?_).1, fun Ω _ c => ?_⟩
    · have a : 1 + (N + 1) * e ≤ (e + 1) ^ (N + 1) := by
        have := one_add_mul_le_pow (a := (e : ℤ)) (by omega) (N + 1)
        rw [add_comm e]; exact_mod_cast this
      have b : (e + 1) ^ (N + 1) ≤ (e + 2) ^ (N + 1) := Nat.pow_le_pow_left (Nat.le_succ _) _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ (e + 2), mul_add]
      omega
    · split_ifs
      · have := (bounded_sum_and_prod_3 (g := e) fun i : Fin (N + 1) => bounded_mono_3 (by have := (μ i).2; omega)
          (bounded_pow_of_bounded (bounded_one_mv_polynomial_variable (Sum.inl i : Fin (N + 1) ⊕ γ)) (μ i))).2
        rwa [Fintype.card_fin] at this
      · exact eq_zero_of_derivation_relation
    · rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_mul, aeval_X, smul_eq_C_mul, AlgebraicCoordinates_1.exi_136]
      split_ifs
      · simp only [map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
      · rw [map_zero, mul_zero, mul_zero]

end ArithmeticPolynomials_5.C.PolynomialCoefficients_5
