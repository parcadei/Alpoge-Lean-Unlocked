import P.ModelLiftingPrinciples_M50874
import P.ValuationEqOneOfOffBoundary_M81394

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1 w_arith.dyadic_derivation_condition

namespace w_arith.is_rational_affine_slice.BivariateSpecialization

def exists_algebraically_closed_lift (G : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ := aeval ![1, Polynomial.X] G

theorem eval_binary_dehomogenization {A : Type} [CommRing A] [Algebra ℚ A] (G : MvPolynomial (Fin 2) ℚ) (a : A) :
    aeval ![1, a] G = Polynomial.aeval a (exists_algebraically_closed_lift G) := by
  have h : (fun i => Polynomial.aeval a ((![1, Polynomial.X] : Fin 2 → Polynomial ℚ) i)) = ![1, a] := by
    funext i
    fin_cases i <;> simp
  rw [exists_algebraically_closed_lift, MvPolynomial.comp_aeval_apply, h]

theorem lift_eq_zero_of_coordinate_eq_zero {G : MvPolynomial (Fin 2) ℚ} (h : aeval exists_branched_fibers_and_pullback.x G = 0) : exists_algebraically_closed_lift G = 0 :=
  transcendental_iff.1 (RatFunc.transcendental_X (K := ℚ)) _ (by rw [← eval_binary_dehomogenization]; exact h)

theorem point_character_one_pair {F : Type} [Field F] [CharZero F] (t : F) : point_character_compatible exists_branched_fibers_and_pullback (![1, t] : Fin 2 → F) := by
  refine ⟨fun h => one_ne_zero (congrFun h 0), fun G _ _ hG => ?_⟩
  exact (eval_binary_dehomogenization G t).trans (by rw [lift_eq_zero_of_coordinate_eq_zero hG, map_zero])

theorem valuation_square_bound_condition {F : Type} [Field F] [CharZero F] (t : F)
    (ht : ∀ O : ValuationSubring F, O.valuation 6 = 1 → O.valuation (t ^ 6 - 1) < 1 →
      ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) :
    branched_equations.finite_parameter_condition ({1 / 6} : Finset F) (![1, t] : Fin 2 → F) := by
  show ∀ O : ValuationSubring F, (∀ c ∈ ({1 / 6} : Finset F), c ∈ O) → ∀ (_ : Fin 1) (b : Fin 2),
    (![1, t] : Fin 2 → F) b ≠ 0 → (∀ i : Fin 2, (![1, t] : Fin 2 → F) i / (![1, t] : Fin 2 → F) b ∈ O) →
      (∃ _ : Fin 1, 1 ≤ O.valuation (aeval (![1, t] : Fin 2 → F) rational_bivariate_polynomial / (![1, t] : Fin 2 → F) b ^ 6)) ∨
        ∃ x, O.valuation x < 1 ∧ ∀ _ : Fin 1,
          O.valuation (aeval (![1, t] : Fin 2 → F) rational_bivariate_polynomial / (![1, t] : Fin 2 → F) b ^ 6) ^ 1 ≤ O.valuation x ^ 2
  intro O hO _ b hb hbO
  have abv_100 : O.valuation 6 = 1 := valuation_eq_one_of_off_boundary O (b := 1 / 6) (by simp) (hO _ (by simp)) (by norm_num)
  have hT : aeval (![1, t] : Fin 2 → F) rational_bivariate_polynomial = t ^ 6 - 1 := by simp [rational_bivariate_polynomial]
  suffices key : 1 ≤ O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ∨
      (O.valuation ((t ^ 6 - 1) / (![1, t] : Fin 2 → F) b ^ 6) ≤ O.valuation (t ^ 6 - 1) ∧
        O.valuation (t ^ 6 - 1) < 1) by
    rw [hT]
    rcases key with key | ⟨hle, hlt⟩
    · exact Or.inl ⟨0, key⟩
    · obtain ⟨ξ, hξ, h_mem_1314⟩ := ht O abv_100 hlt
      exact Or.inr ⟨ξ, hξ, fun _ => by rw [pow_one]; exact hle.trans h_mem_1314⟩
  have hunit : ∀ r : F, O.valuation r = O.valuation (t ^ 6 - 1) →
      1 ≤ O.valuation r ∨ (O.valuation r ≤ O.valuation (t ^ 6 - 1) ∧ O.valuation (t ^ 6 - 1) < 1) := by
    intro r hr
    by_cases hlt : O.valuation (t ^ 6 - 1) < 1
    · exact Or.inr ⟨hr.le, hlt⟩
    · exact Or.inl (hr ▸ not_lt.1 hlt)
  fin_cases b
  · exact hunit _ (by simp)
  · have exc_101 : t ≠ 0 := by simpa using hb
    have hinv : O.valuation     t⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (by simpa using hbO 0)
    rw [map_inv₀, inv_le_one₀   (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 exc_101))] at hinv
    rcases hinv.eq_or_lt with   h1 | h1
    · exact hunit _ (by simp    [map_div₀, ← h1])
    · refine Or.inl (le_of_eq   ?_)
      have h_lt_810 : O.valuation 1 < O.valuation (t ^ 6) := by
        rw [map_pow, map_one]
        exact one_lt_pow₀ h1    (by norm_num)
      simp [map_div₀, Valuation.map_sub_eq_of_lt_left _ h_lt_810, map_pow,
        pow_ne_zero 6 ((Valuation.ne_zero_iff _).2 exc_101)]

theorem aeval_eq_quotient_map (i : Fin 2) :
    aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X i : MvPolynomial (Fin 2) ℚ) = rational_parameter_function * coeff i := by
  fin_cases i <;> simp [coeff, rational_constant_ne_zero, mul_div_cancel₀ _ rational_constant_ne_zero]

theorem valuation_criterion_of_derivation (h : dyadic_derivation_condition.point_transfer_valuation_condition) : valuation_extension_principle_2 := by
  intro F _ _ hF
  obtain ⟨G, g, -, hG, hfin⟩ := h ℚ (RatFunc ℚ) exists_branched_fibers_and_pullback branched_equations 1 2 1 exists_valuation_adapted_coordinates coeff (fun i => X i) rational_parameter_function
    ⟨∅, eq_top_iff.2 fun x _ => by simpa using SubfieldClass.ratCast_mem (⊥ : IntermediateField ℚ ℚ) x⟩
    projective_pair_condition rational_constant_ne_zero (fun i => ⟨isHomogeneous_X ℚ i, aeval_eq_quotient_map i⟩)
  have hP : exists_algebraically_closed_lift G ≠ 0 := fun h0 => hG ((eval_binary_dehomogenization G RatFunc.X).trans (by rw [h0, map_zero]))
  refine ((Polynomial.finite_setOfPred_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ F) hP)).union
    ((hfin F {1 / 6} hF).image fun v => v 0)).subset fun t ht => ?_
  by_cases h0 : aeval (![1, t] : Fin 2 → F) G = 0
  · left
    show Polynomial.IsRoot _ t
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (eval_binary_dehomogenization G t).symm.trans h0
  · right
    refine ⟨fun _ => t, ⟨![1, t], point_character_one_pair t, h0, valuation_square_bound_condition t ht, fun i => ?_⟩, rfl⟩
    fin_cases i
    show t * aeval (![1, t] : Fin 2 → F) (X 0 : MvPolynomial (Fin 2) ℚ) =
      aeval (![1, t] : Fin 2 → F) (X 1 : MvPolynomial (Fin 2) ℚ)
    simp

end w_arith.is_rational_affine_slice.BivariateSpecialization

namespace w_arith.is_rational_affine_slice

theorem integral_integer_condition : integral_integer_condition_1 :=
  BivariateSpecialization.valuation_criterion_of_derivation

end w_arith.is_rational_affine_slice
