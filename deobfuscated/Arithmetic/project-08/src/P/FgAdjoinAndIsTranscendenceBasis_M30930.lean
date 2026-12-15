module
public import P.PowPredDvdDerivative_M92250

@[expose] public section

namespace Corollaries_1

open PowerSeries

private def complex_polynomial_ideal_degree_condition (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma complex_polynomial_ideal_degree_condition.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) (h : e ≤ f) :
    complex_polynomial_ideal_degree_condition p f :=
  fun m i hi => hp m i (by omega)

private lemma complex_polynomial_ideal_degree_condition.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) (hq : complex_polynomial_ideal_degree_condition q e) :
    complex_polynomial_ideal_degree_condition (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma complex_polynomial_ideal_degree_condition.fg_adjoin_and_is_transcendence_basis {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) (hq : complex_polynomial_ideal_degree_condition q e) :
    complex_polynomial_ideal_degree_condition (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma complex_polynomial_ideal_degree_condition.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) (hq : complex_polynomial_ideal_degree_condition q f)
    (h : e + f ≤ g) : complex_polynomial_ideal_degree_condition (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma complex_polynomial_ideal_degree_condition.tendsto_of_flat_valuation_transfer : complex_polynomial_ideal_degree_condition 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma complex_polynomial_ideal_degree_condition.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : complex_polynomial_ideal_degree_condition (p ^ n) g := by
  induction n generalizing g with
  | zero => exact complex_polynomial_ideal_degree_condition.tendsto_of_flat_valuation_transfer.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero (q : ℚ) : complex_polynomial_ideal_degree_condition (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma complex_polynomial_ideal_degree_condition.ideal_degree_constant_indeterminate : complex_polynomial_ideal_degree_condition (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma complex_polynomial_ideal_degree_condition.X : complex_polynomial_ideal_degree_condition (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma complex_polynomial_ideal_degree_condition.derivative_coeff_bound {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : complex_polynomial_ideal_degree_condition p e) :
    complex_polynomial_ideal_degree_condition (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma complex_polynomial_ideal_degree_condition.period_uniformization_nat_cast (k : ℕ) [k.AtLeastTwo] :
    complex_polynomial_ideal_degree_condition (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero _

theorem transform_coeff_vanish {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (power_series_transform (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : complex_polynomial_ideal_degree_condition ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.derivative_coeff_bound
  have h2 := h1.derivative_coeff_bound
  have h3 := h2.derivative_coeff_bound
  have hXs : complex_polynomial_ideal_degree_condition (X + C (Polynomial.C s)) 0 :=
    (complex_polynomial_ideal_degree_condition.X.mono (by norm_num)).add (complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero s)
  have hB : complex_polynomial_ideal_degree_condition (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (complex_polynomial_ideal_degree_condition.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : complex_polynomial_ideal_degree_condition (C Polynomial.X * ψ) 0 := complex_polynomial_ideal_degree_condition.ideal_degree_constant_indeterminate.mul h0 (by norm_num)
  have hY : complex_polynomial_ideal_degree_condition (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero s)).pow 2 le_rfl) (by norm_num)
  have hA : complex_polynomial_ideal_degree_condition (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((complex_polynomial_ideal_degree_condition.period_uniformization_nat_cast 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).fg_adjoin_and_is_transcendence_basis
      ((complex_polynomial_ideal_degree_condition.period_uniformization_nat_cast 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : complex_polynomial_ideal_degree_condition ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero r₁).mul hu (g := 0) (by norm_num))).add (complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero r₀)
  have hR' : complex_polynomial_ideal_degree_condition (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((complex_polynomial_ideal_degree_condition.X.pow 2 (g := 0) (by norm_num)).add
      ((complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero r₁).mul complex_polynomial_ideal_degree_condition.X (g := 0) (by norm_num))).add
      (complex_polynomial_ideal_degree_condition.constant_ideal_degree_zero r₀))
  have hD : complex_polynomial_ideal_degree_condition (power_series_transform (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold power_series_transform
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.fg_adjoin_and_is_transcendence_basis ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end Corollaries_1
