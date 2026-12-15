import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.Cone_M02834

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

namespace intermediate_valuation_condition_holds

open Polynomial

section
variable {K Ω : Type} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω] (O : ValuationSubring Ω)

omit [CharZero Ω] in
theorem aeval_mem_of_integral_coeffs (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : w ∈ O) (P : K[X]) :
    aeval w P ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c => rw [Polynomial.aeval_monomial]; exact mul_mem (hK c) (pow_mem hw k)

theorem deriv_aeval_mem (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_loc_18421 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : w ∈ O) (h_le_1648 : D w ∈ O) (P : K[X]) :
    D (aeval w P) ∈ O := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    refine add_mem (mul_mem (hK c) (mul_mem (natCast_mem _ k) (mul_mem (pow_mem hw _) h_le_1648)))
      (mul_mem (pow_mem hw k) (h_loc_18421 c))

omit [CharZero Ω] in
theorem specialize_rat (hK : ∀ a, algebraMap K Ω a ∈ O) {c : K} (hc : c ≠ 0) :
    O.valuation (algebraMap K Ω c) = 1 := by
  have h1 := (O.valuation_le_one_iff _).2 (hK c)
  have h2 := (O.valuation_le_one_iff _).2 (hK c⁻¹)
  have h3 : O.valuation (algebraMap K Ω c) * O.valuation (algebraMap K Ω c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = _ := h3.symm
    _ ≤ O.valuation (algebraMap K Ω c) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

omit [CharZero Ω] in
theorem valuation_aeval_eq_one_of_constant (hK : ∀ a, algebraMap K Ω a ∈ O) {w : Ω} (hw : O.valuation w < 1)
    (q : K[X]) (hq : q.coeff 0 ≠ 0) : O.valuation (aeval w q) = 1 := by
  have h_loc_8144 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have e : aeval w q = w * aeval w (divX q) + algebraMap K Ω (q.coeff 0) := by
    have := congrArg (Polynomial.aeval w) (X_mul_divX_add q)
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact this.symm
  rw [e, Valuation.map_add_eq_of_lt_right, specialize_rat O hK hq]
  rw [specialize_rat O hK hq, map_mul]
  calc O.valuation w * O.valuation (aeval w (divX q)) ≤ O.valuation w * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O hK h_loc_8144 _)) _
    _ < 1 := by rw [mul_one]; exact hw

theorem derivation_mul_div_mul (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x * y) / (x * y) = D x / x + D y / y := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_deriv_div_8 (D : Derivation ℚ Ω Ω) {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_derivative_pow_1 (D : Derivation ℚ Ω Ω) {x : Ω} (hx : x ≠ 0) (k : ℕ) :
    D (x ^ k) / x ^ k = k * (D x / x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, derivation_mul_div_mul D (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem log_deriv_mem_of_valuation_one (D : Derivation ℚ Ω Ω) {x : Ω} (hx : O.valuation x = 1) (hD : D x ∈ O) :
    D x / x ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, hx, div_one, O.valuation_le_one_iff]
  exact hD

theorem log_deriv_polynomial_eval_integral (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_loc_18421 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_le_1648 : D w ∈ O) (h_loc_24226 : D w / w ∈ O) (P : K[X]) (hP : aeval w P ≠ 0) :
    D (aeval w P) / aeval w P ∈ O := by
  have h_loc_8144 : w ∈ O := (O.valuation_le_one_iff _).1 hw.le
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  obtain ⟨q, h_loc_3991, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP0 0
  rw [map_zero, sub_zero, X_dvd_iff] at hnd
  rw [map_zero, sub_zero] at h_loc_3991
  have tangent_size_one_of_height_axioms := valuation_aeval_eq_one_of_constant O hK hw q hnd
  have tan_101 : aeval w q ≠ 0 := by
    intro h; rw [h, map_zero] at tangent_size_one_of_height_axioms; exact zero_ne_one tangent_size_one_of_height_axioms
  rw [h_loc_3991, map_mul, map_pow, Polynomial.aeval_X, derivation_mul_div_mul D (pow_ne_zero _ hw0) tan_101, log_derivative_pow_1 D hw0]
  exact add_mem (mul_mem (natCast_mem _ _) h_loc_24226)
    (log_deriv_mem_of_valuation_one O D tangent_size_one_of_height_axioms (deriv_aeval_mem O D hK h_loc_18421 h_loc_8144 h_le_1648 q))

theorem log_deriv_integral_of_generators (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_loc_18421 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (hw : O.valuation w < 1) (hw0 : w ≠ 0)
    (h_le_1648 : D w ∈ O) (h_loc_24226 : D w / w ∈ O) (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) : D x / x ∈ O := by
  by_cases hx : x = 0
  · rw [hx, div_zero]; exact zero_mem _
  obtain ⟨r, s, rfl⟩ := hgen x
  have hr : aeval w r ≠ 0 := fun h => hx (by rw [h, zero_div])
  have hs : aeval w s ≠ 0 := fun h => hx (by rw [h, div_zero])
  rw [log_deriv_div_8 D hr hs]
  exact sub_mem (log_deriv_polynomial_eval_integral O D hK h_loc_18421 hw hw0 h_le_1648 h_loc_24226 r hr)
    (log_deriv_polynomial_eval_integral O D hK h_loc_18421 hw hw0 h_le_1648 h_loc_24226 s hs)

theorem derivation_integral_of_generator (D : Derivation ℚ Ω Ω) (hK : ∀ a, algebraMap K Ω a ∈ O)
    (h_loc_18421 : ∀ a, D (algebraMap K Ω a) ∈ O) {w : Ω} (h_loc_8144 : w ∈ O) (h_le_1648 : D w ∈ O)
    (hgen : ∀ x : Ω, ∃ r s : K[X], x = aeval w r / aeval w s)
    (x : Ω) (hx : O.valuation x = 1) : D x / x ∈ O := by
  classical
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact zero_ne_one hx
  obtain ⟨r, s, hrs⟩ := hgen x
  have hs : aeval w s ≠ 0 := fun h => hx0 (by rw [hrs, h, div_zero])
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (map_zero _)
  set g := GCDMonoid.gcd r s
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hs0
  have hr' : g * (r / g) = r := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)
  have hs' : g * (s / g) = s := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)
  obtain ⟨A, B, hAB⟩ := isCoprime_div_gcd_div_gcd (p := r) hs0
  set maximal_valuation_difference := aeval w (r / g)
  set S1 := aeval w (s / g)
  have h_loc_18451 : aeval w g ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul, h, zero_mul]
  have hS1 : S1 ≠ 0 := by
    intro h; apply hs; rw [← hs', map_mul]; simp [S1] at h; simp [h]
  have hxe : x = maximal_valuation_difference / S1 := by
    rw [hrs, ← hr', ← hs', map_mul, map_mul, mul_div_mul_left _ _ h_loc_18451]
  have hsum : aeval w A * maximal_valuation_difference + aeval w B * S1 = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hAB, map_one]
  have diagonal_exponent_le_add_one : ∀ P : K[X], O.valuation (aeval w P) ≤ 1 := fun P =>
    (O.valuation_le_one_iff _).2 (aeval_mem_of_integral_coeffs O hK h_loc_8144 P)
  have hRS : O.valuation maximal_valuation_difference = O.valuation S1 := by
    have : maximal_valuation_difference = x * S1 := by rw [hxe, div_mul_cancel₀ _ hS1]
    rw [this, map_mul, hx, one_mul]
  have h_loc_14145 : O.valuation S1 = 1 := by
    refine le_antisymm (diagonal_exponent_le_add_one _) (not_lt.1 fun hlt => ?_)
    have h1 : O.valuation (aeval w A * maximal_valuation_difference + aeval w B * S1) < 1 := by
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation maximal_valuation_difference := mul_le_mul_left (diagonal_exponent_le_add_one A) _
          _ < 1 := by rw [one_mul, hRS]; exact hlt
      · rw [map_mul]
        calc _ ≤ 1 * O.valuation S1 := mul_le_mul_left (diagonal_exponent_le_add_one B) _
          _ < 1 := by rw [one_mul]; exact hlt
    rw [hsum, map_one] at h1
    exact lt_irrefl _ h1
  have h_loc_18590 : O.valuation maximal_valuation_difference = 1 := hRS.trans h_loc_14145
  have hR1 : maximal_valuation_difference ≠ 0 := by intro h; rw [h, map_zero] at h_loc_18590; exact zero_ne_one h_loc_18590
  rw [hxe, log_deriv_div_8 D hR1 hS1]
  exact sub_mem (log_deriv_mem_of_valuation_one O D h_loc_18590 (deriv_aeval_mem O D hK h_loc_18421 h_loc_8144 h_le_1648 _))
    (log_deriv_mem_of_valuation_one O D h_loc_14145 (deriv_aeval_mem O D hK h_loc_18421 h_loc_8144 h_le_1648 _))

end

end intermediate_valuation_condition_holds

theorem intermediate_valuation_condition_holds : derivation_height_integrality := by
  intro n X R O ξ hK hu
  have hu0 : R.u ≠ 0 := fun h => R.free (h ▸ isAlgebraic_zero)
  have h_loc_18421 : ∀ a c, R.D a (algebraMap X.K R.Ω c) ∈ O := by
    intro a c
    refine Fin.cases ?_ (fun j => ?_) a
    · rw [R.euler.2]; exact zero_mem _
    · rw [(R.extend j).2]; exact hK _
  have h_loc_14607 : ∀ a, R.D a R.u = R.u ∨ R.D a R.u = 0 := fun a =>
    Fin.cases (Or.inl R.euler.1) (fun j => Or.inr (R.extend j).1) a
  have hgen : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
      x = Polynomial.aeval R.u r / Polynomial.aeval R.u s := fun x =>
    (IntermediateField.mem_adjoin_simple_iff X.K x).1
      (by rw [R.top]; exact IntermediateField.mem_top)
  have h_loc_576 : ∀ a i, R.D a (ξ i) / ξ i ∈ O := by
    intro a i
    rcases lt_trichotomy (O.valuation R.u) 1 with h | h | h
    · have h_mem_540 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_366 : R.D a R.u ∈ O := by
        rcases h_loc_14607 a with e | e <;> rw [e]
        · exact h_mem_540
        · exact zero_mem _
      have hdu : R.D a R.u / R.u ∈ O := by
        rcases h_loc_14607 a with e | e <;> rw [e]
        · rw [div_self hu0]; exact one_mem _
        · rw [zero_div]; exact zero_mem _
      exact intermediate_valuation_condition_holds.log_deriv_integral_of_generators O (R.D a) hK (h_loc_18421 a) h hu0 h_mem_366 hdu hgen (ξ i)
    · have h_mem_540 : R.u ∈ O := (O.valuation_le_one_iff _).1 h.le
      have h_mem_366 : R.D a R.u ∈ O := by
        rcases h_loc_14607 a with e | e <;> rw [e]
        · exact h_mem_540
        · exact zero_mem _
      exact intermediate_valuation_condition_holds.derivation_integral_of_generator O (R.D a) hK (h_loc_18421 a) h_mem_540 h_mem_366 hgen (ξ i) (hu h i)
    · have hw : O.valuation R.u⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
      have hw0 : R.u⁻¹ ≠ 0 := inv_ne_zero hu0
      have h_loc_8144 : R.u⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hw.le
      have h_le_1648 : R.D a R.u⁻¹ = -R.u⁻¹ ∨ R.D a R.u⁻¹ = 0 := by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        rcases h_loc_14607 a with e | e <;> rw [e]
        · left; field_simp
        · right; simp
      have h_mem_203 : R.D a R.u⁻¹ ∈ O := by
        rcases h_le_1648 with e | e <;> rw [e]
        · exact neg_mem h_loc_8144
        · exact zero_mem _
      have h_loc_24226 : R.D a R.u⁻¹ / R.u⁻¹ ∈ O := by
        rcases h_le_1648 with e | e <;> rw [e]
        · rw [neg_div, div_self hw0]; exact neg_mem (one_mem _)
        · rw [zero_div]; exact zero_mem _
      have htop : IntermediateField.adjoin X.K {R.u⁻¹} = ⊤ := by
        refine top_le_iff.1 ?_
        rw [← R.top, IntermediateField.adjoin_simple_le_iff]
        have := inv_mem (IntermediateField.mem_adjoin_simple_self X.K R.u⁻¹)
        rwa [inv_inv] at this
      have h_loc_18392 : ∀ x : R.Ω, ∃ r s : Polynomial X.K,
          x = Polynomial.aeval R.u⁻¹ r / Polynomial.aeval R.u⁻¹ s := fun x =>
        (IntermediateField.mem_adjoin_simple_iff X.K x).1
          (by rw [htop]; exact IntermediateField.mem_top)
      exact intermediate_valuation_condition_holds.log_deriv_integral_of_generators O (R.D a) hK (h_loc_18421 a) hw hw0 h_mem_203 h_loc_24226 h_loc_18392 (ξ i)
  unfold derivation_height
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine zsmul_mem (prod_mem fun i _ => ?_) _
  simp only [Matrix.of_apply]
  exact h_loc_576 _ _

end w_arith.PolynomialLinearAlgebra_1.Cone
