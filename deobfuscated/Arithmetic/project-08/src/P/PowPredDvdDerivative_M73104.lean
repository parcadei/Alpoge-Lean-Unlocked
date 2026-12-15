module
public import P.DegreeOfPderivLe_M37810
public import P.PowerSeriesDerivativeMul_M70918

@[expose] public section

namespace Corollaries_1

open PowerSeries Corollaries_1.MvPolynomialSupport

variable {K : Type} [Field K]

private noncomputable def power_series_eval (j₀ : K) (ψ : K⟦X⟧) : MvPolynomial (Fin 2) K →ₐ[K] K⟦X⟧ :=
  MvPolynomial.aeval ![C j₀ + X, C j₀ + ψ]

private theorem series_eval_first_variable (j₀ : K) (ψ : K⟦X⟧) :
    power_series_eval j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by
  simp [power_series_eval]

private theorem series_eval_second_variable (j₀ : K) (ψ : K⟦X⟧) :
    power_series_eval j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by
  simp [power_series_eval]

private theorem derivative_bivariate_series_eval (j₀ : K) (ψ : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    derivative (power_series_eval j₀ ψ P) = power_series_eval j₀ ψ (MvPolynomial.pderiv 0 P) +
      power_series_eval j₀ ψ (MvPolynomial.pderiv 1 P) * derivative ψ := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · simp only [map_add, hp, hq]; ring
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, series_eval_first_variable, hp]; ring
    · simp [Derivation.leibniz, MvPolynomial.pderiv_X, series_eval_second_variable, hp]; ring

private theorem x_pow_dvd_eval_sub (j₀ : K) {ψ χ : K⟦X⟧} {N : ℕ} (h : (X : K⟦X⟧) ^ N ∣ ψ - χ)
    (P : MvPolynomial (Fin 2) K) : (X : K⟦X⟧) ^ N ∣ power_series_eval j₀ ψ P - power_series_eval j₀ χ P := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hp hq
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [map_mul, series_eval_first_variable]
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp _
    · simp only [map_mul, series_eval_second_variable]
      have : power_series_eval j₀ ψ p * (C j₀ + ψ) - power_series_eval j₀ χ p * (C j₀ + χ) =
          (power_series_eval j₀ ψ p - power_series_eval j₀ χ p) * (C j₀ + ψ) + power_series_eval j₀ χ p * (ψ - χ) := by ring
      rw [this]; exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right h _)

private theorem series_eval_partial_derivative (j₀ : K) (ψ t : K⟦X⟧) (P : MvPolynomial (Fin 2) K) :
    t ^ 2 ∣ power_series_eval j₀ (ψ + t) P - power_series_eval j₀ ψ P - power_series_eval j₀ ψ (MvPolynomial.pderiv 1 P) * t := by
  induction P using MvPolynomial.induction_on with
  | C a => ?_
  | add p q hp hq => ?_
  | mul_X p i hp => ?_
  · simp
  · have : power_series_eval j₀ (ψ + t) (p + q) - power_series_eval j₀ ψ (p + q) -
        power_series_eval j₀ ψ (MvPolynomial.pderiv 1 (p + q)) * t =
        (power_series_eval j₀ (ψ + t) p - power_series_eval j₀ ψ p - power_series_eval j₀ ψ (MvPolynomial.pderiv 1 p) * t) +
        (power_series_eval j₀ (ψ + t) q - power_series_eval j₀ ψ q - power_series_eval j₀ ψ (MvPolynomial.pderiv 1 q) * t) := by
      simp only [map_add]; ring
    rw [this]; exact dvd_add hp hq
  · obtain ⟨r, hr⟩ := hp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine ⟨r * (C j₀ + X), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, series_eval_first_variable,
        smul_eq_mul]
      simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, map_zero, mul_zero, zero_add]
      linear_combination (C j₀ + X) * hr
    · refine ⟨power_series_eval j₀ ψ (MvPolynomial.pderiv 1 p) + r * (C j₀ + ψ + t), ?_⟩
      simp only [map_mul, map_add, Derivation.leibniz, MvPolynomial.pderiv_X, series_eval_second_variable,
        smul_eq_mul, Pi.single_eq_same, mul_one]
      linear_combination (C j₀ + ψ + t) * hr

private noncomputable def auxiliary_polynomial_iterate (A P : MvPolynomial (Fin 2) K) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  MvPolynomial.pderiv 1 A * (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P) -
    (m : MvPolynomial (Fin 2) K) * P * (MvPolynomial.pderiv 1 A *
      MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A) -
      MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))

private noncomputable def transform_bivariate_1 (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  -MvPolynomial.pderiv 0 A

private noncomputable def binary_polynomial_transform (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  auxiliary_polynomial_iterate A (transform_bivariate_1 A) 1

private noncomputable def first_variable_transform (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  auxiliary_polynomial_iterate A (binary_polynomial_transform A) 3

private noncomputable def second_variable_transform (A : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  let x : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let a := MvPolynomial.pderiv 1 A
  (2 * transform_bivariate_1 A * first_variable_transform A - 3 * binary_polynomial_transform A ^ 2) *
      (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
    transform_bivariate_1 A ^ 4 * a ^ 2 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
    transform_bivariate_1 A ^ 2 * a ^ 4 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

private theorem pow_pred_dvd_derivative {f : K⟦X⟧} {n : ℕ} (h : (X : K⟦X⟧) ^ n ∣ f) :
    (X : K⟦X⟧) ^ (n - 1) ∣ derivative f := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [coeff_derivative, h (m + 1) (by omega), zero_mul]

private theorem eval_implicit_derivative (A P : MvPolynomial (Fin 2) K) (j₀ : K) (ψ d : K⟦X⟧) (m : ℕ) :
    power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 3) * derivative d -
        power_series_eval j₀ ψ (auxiliary_polynomial_iterate A P (m + 1)) =
      power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ 2 *
          derivative (power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - power_series_eval j₀ ψ P) +
        power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) * power_series_eval j₀ ψ (MvPolynomial.pderiv 1 P) *
          derivative (power_series_eval j₀ ψ A) -
        (m + 1) * (power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) *
            power_series_eval j₀ ψ (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A)) -
          power_series_eval j₀ ψ (MvPolynomial.pderiv 0 A) *
            power_series_eval j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))) *
          (power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - power_series_eval j₀ ψ P) -
        (m + 1) * power_series_eval j₀ ψ (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A)) *
          derivative (power_series_eval j₀ ψ A) *
          (power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ (m + 1) * d - power_series_eval j₀ ψ P +
            power_series_eval j₀ ψ P) := by
  rw [map_sub, Derivation.leibniz, derivative_pow, derivative_bivariate_series_eval j₀ ψ P,
    derivative_bivariate_series_eval j₀ ψ A, derivative_bivariate_series_eval j₀ ψ (MvPolynomial.pderiv 1 A)]
  simp only [auxiliary_polynomial_iterate, map_sub, map_mul, map_natCast, smul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem eval_differential_residual (A : MvPolynomial (Fin 2) K) (j₀ : K) (ψ : K⟦X⟧) {M : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ power_series_eval j₀ ψ A) :
    (X : K⟦X⟧) ^ (M - 3) ∣ power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) ^ 6 * shifted_power_series_1 j₀ ψ -
      power_series_eval j₀ ψ (second_variable_transform A) := by
  set a := power_series_eval j₀ ψ (MvPolynomial.pderiv 1 A) with ha
  set p1 := power_series_eval j₀ ψ (transform_bivariate_1 A) with hp1
  set p2 := power_series_eval j₀ ψ (binary_polynomial_transform A) with hp2
  set projection_eq_of_bracket_eq_zero := power_series_eval j₀ ψ (first_variable_transform A) with hp3
  have hE : (X : K⟦X⟧) ^ (M - 1) ∣ derivative (power_series_eval j₀ ψ A) := pow_pred_dvd_derivative hM
  have he1 : a ^ (0 + 1) * derivative ψ - p1 = derivative (power_series_eval j₀ ψ A) := by
    rw [derivative_bivariate_series_eval, hp1, transform_bivariate_1, map_neg, ha]; ring
  have h1 : (X : K⟦X⟧) ^ (M - 1) ∣ a ^ (0 + 1) * derivative ψ - p1 := he1 ▸ hE
  have h2 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 := by
    have hs := eval_implicit_derivative A (transform_bivariate_1 A) j₀ ψ (derivative ψ) 0
    rw [← ha, ← hp1] at hs
    rw [hp2, binary_polynomial_transform, show (2 + 1 : ℕ) = 0 + 3 from rfl, hs]
    have hd := pow_pred_dvd_derivative h1
    have hle_121 : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (power_series_eval j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h_loc_21736 : (X : K⟦X⟧) ^ (M - 2) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
      (pow_dvd_pow _ (by omega)).trans h1
    have hd' : (X : K⟦X⟧) ^ (M - 2) ∣ derivative (a ^ (0 + 1) * derivative ψ - p1) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hle_121 _))
      (dvd_mul_of_dvd_right h_loc_21736 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hle_121 _) _)
  have h3 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (4 + 1) * derivative (derivative (derivative ψ)) - projection_eq_of_bracket_eq_zero := by
    have hs := eval_implicit_derivative A (binary_polynomial_transform A) j₀ ψ (derivative (derivative ψ)) 2
    rw [← ha, ← hp2] at hs
    rw [hp3, first_variable_transform, show (4 + 1 : ℕ) = 2 + 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl, hs]
    have hd := pow_pred_dvd_derivative h2
    have hle_121 : (X : K⟦X⟧) ^ (M - 3) ∣ derivative (power_series_eval j₀ ψ A) :=
      (pow_dvd_pow _ (by omega)).trans hE
    have h2' : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
      (pow_dvd_pow _ (by omega)).trans h2
    have hd' : (X : K⟦X⟧) ^ (M - 3) ∣
        derivative (a ^ (2 + 1) * derivative (derivative ψ) - p2) :=
      (pow_dvd_pow _ (by omega)).trans hd
    exact dvd_sub (dvd_sub (dvd_add (dvd_mul_of_dvd_right hd' _) (dvd_mul_of_dvd_right hle_121 _))
      (dvd_mul_of_dvd_right h2' _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hle_121 _) _)
  have h_loc_7385 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (0 + 1) * derivative ψ - p1 :=
    (pow_dvd_pow _ (by omega)).trans h1
  have h_le_1353 : (X : K⟦X⟧) ^ (M - 3) ∣ a ^ (2 + 1) * derivative (derivative ψ) - p2 :=
    (pow_dvd_pow _ (by omega)).trans h2
  set e1 := a ^ (0 + 1) * derivative ψ - p1 with h_arg_4936
  set e2 := a ^ (2 + 1) * derivative (derivative ψ) - p2 with h_arg_8290
  set spe_100 := a ^ (4 + 1) * derivative (derivative (derivative ψ)) - projection_eq_of_bracket_eq_zero with h_arg_5171
  have hx : power_series_eval j₀ ψ (MvPolynomial.X 0) = C j₀ + X := by simp [power_series_eval]
  have hy : power_series_eval j₀ ψ (MvPolynomial.X 1) = C j₀ + ψ := by simp [power_series_eval]
  set x := C j₀ + (X : K⟦X⟧) with hxd
  set y := C j₀ + ψ with h_loc_14963
  have key : a ^ 6 * shifted_power_series_1 j₀ ψ - power_series_eval j₀ ψ (second_variable_transform A) =
      e1 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (2 * projection_eq_of_bracket_eq_zero + 2 * spe_100) +
          (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) * a ^ 2 *
            (4 * p1 ^ 3 + 6 * p1 ^ 2 * e1 + 4 * p1 * e1 ^ 2 + e1 ^ 3) -
          (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) * a ^ 4 * (2 * p1 + e1)) +
        e2 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * (-3) * (2 * p2 + e2)) +
        spe_100 * ((x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * 2 * p1) := by
    simp only [second_variable_transform, shifted_power_series_1, map_add, map_sub, map_mul, map_pow, map_ofNat, hx, hy,
      ← ha, ← hp1, ← hp2, ← hp3, h_arg_4936, h_arg_8290, h_arg_5171]
    ring
  rw [key]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left h_loc_7385 _) (dvd_mul_of_dvd_left h_le_1353 _))
    (dvd_mul_of_dvd_left h3 _)

private theorem degree_of_numeral (i : Fin 2) (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_ofNat (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem degree_of_nat_cast (i : Fin 2) (n : ℕ) :
    (n : MvPolynomial (Fin 2) K).degreeOf i = 0 := by
  rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K) n]
  exact MvPolynomial.degreeOf_C _ _

private theorem degree_of_variable_le (i k : Fin 2) :
    (MvPolynomial.X k : MvPolynomial (Fin 2) K).degreeOf i ≤ if i = k then 1 else 0 := by
  rw [MvPolynomial.degreeOf_X]

private theorem degree_of_quartic_factor_le (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 * (MvPolynomial.X k - 1728) ^ 2).degreeOf i ≤
      if i = k then 4 else 0 := by
  have h1 := degree_of_variable_le (K := K) i k
  have h2 : ((MvPolynomial.X k : MvPolynomial (Fin 2) K) - 1728).degreeOf i ≤
      if i = k then 1 else 0 :=
    (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le h1 (by rw [degree_of_numeral]; omega))
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h2)
  split_ifs at h3 h4 ⊢ <;> omega

private theorem degree_of_quadratic_factor_le (i k : Fin 2) :
    ((MvPolynomial.X k : MvPolynomial (Fin 2) K) ^ 2 - 1968 * MvPolynomial.X k +
      2654208).degreeOf i ≤ if i = k then 2 else 0 := by
  have h1 := degree_of_variable_le (K := K) i k
  have h3 := (MvPolynomial.degreeOf_pow_le i (MvPolynomial.X k : MvPolynomial (Fin 2) K) 2).trans
    (Nat.mul_le_mul_left 2 h1)
  have h4 := (MvPolynomial.degreeOf_mul_le i (1968 : MvPolynomial (Fin 2) K)
    (MvPolynomial.X k)).trans (Nat.add_le_add_left h1 _)
  rw [degree_of_numeral] at h4
  refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ (by rw [degree_of_numeral]; omega))
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_) <;>
    split_ifs at h3 h4 ⊢ <;> omega

private theorem degree_of_implicit_derivative_le {A P : MvPolynomial (Fin 2) K} {δ d : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) (hP : P.degreeOf i ≤ d) (m : ℕ) :
    (auxiliary_polynomial_iterate A P m).degreeOf i ≤ 2 * δ + d := by
  have ha := (degree_of_pderiv_le i 1 A).trans (hA i)
  have hx := (degree_of_pderiv_le i 0 A).trans (hA i)
  have hax := ((degree_of_pderiv_le i 0 _).trans (degree_of_pderiv_le i 1 A)).trans (hA i)
  have hay := ((degree_of_pderiv_le i 1 _).trans (degree_of_pderiv_le i 1 A)).trans (hA i)
  have hpx := (degree_of_pderiv_le i 0 P).trans hP
  have hpy := (degree_of_pderiv_le i 1 P).trans hP
  unfold auxiliary_polynomial_iterate
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have := (MvPolynomial.degreeOf_sub_le i (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 P)
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 P)).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hpx))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hpy)))
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := (MvPolynomial.degreeOf_mul_le i (m : MvPolynomial (Fin 2) K) P).trans
      (Nat.add_le_add_right (le_of_eq (degree_of_nat_cast i m)) _)
    have h2 := (MvPolynomial.degreeOf_sub_le i
      (MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 A))
      (MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 A))).trans
      (max_le ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hax))
        ((MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add hx hay)))
    omega

private theorem transformed_degree_bound {A : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ δ) (i : Fin 2) : (second_variable_transform A).degreeOf i ≤ 6 * δ + 4 := by
  have ha := (degree_of_pderiv_le i 1 A).trans (hA i)
  have h1 : (transform_bivariate_1 A).degreeOf i ≤ δ := by
    unfold transform_bivariate_1
    rw [MvPolynomial.degreeOf_neg]
    exact (degree_of_pderiv_le i 0 A).trans (hA i)
  have h2 : (binary_polynomial_transform A).degreeOf i ≤ 2 * δ + δ := degree_of_implicit_derivative_le hA i h1 1
  have h3 : (first_variable_transform A).degreeOf i ≤ 2 * δ + (2 * δ + δ) := degree_of_implicit_derivative_le hA i h2 3
  have qx := degree_of_quartic_factor_le (K := K) i 0
  have h_loc_2896 := degree_of_quartic_factor_le (K := K) i 1
  have variable_degree_and_coeff_le := degree_of_quadratic_factor_le (K := K) i 0
  have auxiliary_polynomial_substitution_1 := degree_of_quadratic_factor_le (K := K) i 1
  have hxy : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  unfold second_variable_transform
  simp only
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have u1 : (2 * transform_bivariate_1 A * first_variable_transform A).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i (2 * transform_bivariate_1 A) (first_variable_transform A)).trans
          (Nat.add_le_add ((MvPolynomial.degreeOf_mul_le i 2 (transform_bivariate_1 A)).trans
            (Nat.add_le_add (le_of_eq (degree_of_numeral i 2)) h1)) h3)
        omega
      have mem_subfield_of_algebraic_sequence : (3 * binary_polynomial_transform A ^ 2).degreeOf i ≤ 6 * δ := by
        have := (MvPolynomial.degreeOf_mul_le i 3 (binary_polynomial_transform A ^ 2)).trans
          (Nat.add_le_add (le_of_eq (degree_of_numeral i 3))
            ((MvPolynomial.degreeOf_pow_le i (binary_polynomial_transform A) 2).trans (Nat.mul_le_mul_left 2 h2)))
        omega
      have t1 := (MvPolynomial.degreeOf_sub_le i (2 * transform_bivariate_1 A * first_variable_transform A)
        (3 * binary_polynomial_transform A ^ 2)).trans (max_le u1 mem_subfield_of_algebraic_sequence)
      have t2 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add qx h_loc_2896)
      rcases hxy with rfl | rfl <;> simp at t2 <;> omega
    · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
      have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
          ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 h1))
          ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 ha)))) auxiliary_polynomial_substitution_1)
      rcases hxy with rfl | rfl <;> simp at t1 qx <;> omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have t1 := (MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (Nat.add_le_add
        ((MvPolynomial.degreeOf_pow_le i _ 2).trans (Nat.mul_le_mul_left 2 h1))
        ((MvPolynomial.degreeOf_pow_le i _ 4).trans (Nat.mul_le_mul_left 4 ha)))) variable_degree_and_coeff_le)
    rcases hxy with rfl | rfl <;> simp at t1 h_loc_2896 <;> omega

private theorem matrix_vanishing_criterion (j₀ : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) {M k : ℕ}
    (hM : (X : K⟦X⟧) ^ M ∣ power_series_eval j₀ φ A) (hk : k ≤ M) {w : K⟦X⟧} (hw : IsUnit w)
    (ha : power_series_eval j₀ φ (MvPolynomial.pderiv 1 A) = X ^ k * w) :
    ∃ ψ : K⟦X⟧, (X : K⟦X⟧) ^ (M - k) ∣ ψ - φ ∧ (X : K⟦X⟧) ^ (2 * (M - k)) ∣ power_series_eval j₀ ψ A := by
  obtain ⟨e, he⟩ := hM
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨r, hr⟩ := series_eval_partial_derivative j₀ φ (-(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧))) A
  refine ⟨φ + -(X ^ (M - k) * e * (↑(v⁻¹) : K⟦X⟧)), ⟨-(e * (↑(v⁻¹) : K⟦X⟧)), by ring⟩,
    ⟨(e * (↑(v⁻¹) : K⟦X⟧)) ^ 2 * r, ?_⟩⟩
  have h_loc_13758 : (X : K⟦X⟧) ^ M = X ^ k * X ^ (M - k) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have wed_100 : (↑v : K⟦X⟧) * (↑(v⁻¹) : K⟦X⟧) = 1 := Units.mul_inv v
  rw [he, ha, h_loc_13758] at hr
  have h2 : (X : K⟦X⟧) ^ (2 * (M - k)) = (X ^ (M - k)) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2]
  linear_combination hr - X ^ k * X ^ (M - k) * e * wed_100

theorem bivariate_polynomial_relation_1 : series_eval_eq_zero_of_high_order := by
  intro K _ _ j₀ u φ A δ degree_budget hu hφ hA exists_weighted_homogeneous_monic_relation hdvd
  change (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ power_series_eval (j₀ : K) φ A at hdvd
  change power_series_eval (j₀ : K) φ A = 0
  have h_mem_2487 := orbit_series_equation hφ
  have h_loc_16249 : ∀ (ψ : K⟦X⟧) (R : Polynomial K), power_series_eval (j₀ : K) ψ
      (Polynomial.aeval (MvPolynomial.X 0) R) = Polynomial.aeval (C (j₀ : K) + X) R := by
    intro ψ R
    rw [← Polynomial.aeval_algHom_apply]
    simp [power_series_eval]
  have helim : ∀ {B : MvPolynomial (Fin 2) K} {b N : ℕ}, 0 < A.degreeOf 1 → ¬ A ∣ B →
      (∀ i, B.degreeOf i ≤ b) → (X : K⟦X⟧) ^ N ∣ power_series_eval (j₀ : K) φ A →
      (X : K⟦X⟧) ^ N ∣ power_series_eval (j₀ : K) φ B → N ≤ 2 * δ * b := by
    intro B b N hpos hAB hb h_mem_1609 hNB
    obtain ⟨R, hlo_118, h_loc_13445, U, V, hUV⟩ := exists_bounded_eliminant hA hpos hAB exists_weighted_homogeneous_monic_relation hb
    have hN : (X : K⟦X⟧) ^ N ∣ Polynomial.aeval (C (j₀ : K) + X) R := by
      rw [← h_loc_16249 φ R, hUV, map_add, map_mul, map_mul]
      exact dvd_add (dvd_mul_of_dvd_right h_mem_1609 _) (dvd_mul_of_dvd_right hNB _)
    exact (x_pow_dvd_aeval_le_nat_degree _ hlo_118 hN).trans h_loc_13445
  by_cases h1 : A.degreeOf 1 = 0
  · exfalso
    obtain ⟨R, h_loc_23105, rfl⟩ := exists_univariate_of_degree_second_zero h1
    have hR : R ≠ 0 := by
      rintro rfl
      simp at hA
    rw [h_loc_16249] at hdvd
    have := x_pow_dvd_aeval_le_nat_degree _ hR hdvd
    have := exists_weighted_homogeneous_monic_relation 0
    nlinarith
  have hpos : 0 < A.degreeOf 1 := Nat.pos_of_ne_zero h1
  have hδ : 1 ≤ δ := hpos.trans_le (exists_weighted_homogeneous_monic_relation 1)
  have h_loc_19519 : ¬ (X : K⟦X⟧) ^ (2 * δ * δ + 1) ∣
      power_series_eval (j₀ : K) φ (MvPolynomial.pderiv 1 A) := by
    intro h
    have := helim hpos (irreducible_not_dvd_partial_derivative hA hpos)
      (fun i => (degree_of_pderiv_le i 1 A).trans (exists_weighted_homogeneous_monic_relation i))
      ((pow_dvd_pow _ (by nlinarith)).trans hdvd) h
    omega
  obtain ⟨k, hk, w, hw, ha⟩ := exists_pow_mul_unit_of_not_dvd h_loc_19519
  by_cases hB : A ∣ second_variable_transform A
  · have step : ∀ M, 60 * δ ^ 2 + 1 ≤ M → (X : K⟦X⟧) ^ M ∣ power_series_eval (j₀ : K) φ A →
        (X : K⟦X⟧) ^ (M + 1) ∣ power_series_eval (j₀ : K) φ A := by
      intro M hM h_mem_252
      have h_le_3868 : 8 * k + 5 ≤ M := by nlinarith
      obtain ⟨ψ, hψφ, h_loc_23242⟩ := matrix_vanishing_criterion (j₀ : K) φ A h_mem_252 (by omega) hw ha
      obtain ⟨w', hw', ha'⟩ : ∃ w' : K⟦X⟧, IsUnit w' ∧
          power_series_eval (j₀ : K) ψ (MvPolynomial.pderiv 1 A) = X ^ k * w' := by
        obtain ⟨r, hr⟩ := x_pow_dvd_eval_sub (j₀ : K) hψφ (MvPolynomial.pderiv 1 A)
        refine ⟨w + X ^ (M - k - k) * r, ?_, ?_⟩
        · rw [PowerSeries.isUnit_iff_constantCoeff] at hw ⊢
          have : M - k - k ≠ 0 := by omega
          simpa [map_add, map_mul, map_pow, constantCoeff_X, zero_pow this] using hw
        · have e : (X : K⟦X⟧) ^ (M - k) = X ^ k * X ^ (M - k - k) := by
            rw [← pow_add]; congr 1; omega
          rw [e] at hr
          linear_combination hr + ha
      have happ := eval_differential_residual A (j₀ : K) ψ h_loc_23242
      obtain ⟨CartierOperator, h_le_745⟩ := hB
      have h_loc_18285 : (X : K⟦X⟧) ^ (2 * (M - k)) ∣ power_series_eval (j₀ : K) ψ (second_variable_transform A) := by
        rw [h_le_745, map_mul]
        exact dvd_mul_of_dvd_left h_loc_23242 _
      have abv_100 : (X : K⟦X⟧) ^ (2 * (M - k) - 3) ∣ (X ^ k * w') ^ 6 * shifted_power_series_1 (j₀ : K) ψ := by
        rw [← ha']
        have := dvd_add happ ((pow_dvd_pow X (Nat.sub_le _ 3)).trans h_loc_18285)
        simpa using this
      have h_loc_20278 : (X : K⟦X⟧) ^ (2 * (M - k) - 3 - 6 * k) ∣ shifted_power_series_1 (j₀ : K) ψ := by
        have e1 : 2 * (M - k) - 3 = 6 * k + (2 * (M - k) - 3 - 6 * k) := by omega
        rw [e1, pow_add, mul_pow, ← pow_mul, mul_comm k 6, mul_assoc] at abv_100
        have h_ne_zero_575 := (mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)).mp abv_100
        exact ((hw'.pow 6).dvd_mul_left).mp h_ne_zero_575
      have hc := PowerSeries.X_pow_dvd_iff.mp hψφ
      have h0 := hc 0 (by omega)
      have h1 := hc 1 (by omega)
      simp only [map_sub, sub_eq_zero] at h0 h1
      have h_ne_zero_999 : constantCoeff ψ = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, h0, coeff_zero_eq_constantCoeff_apply, hφ.1]
      have h_loc_9372 : coeff 1 ψ = u := by rw [h1, hφ.2.1]
      have huniq := series_solution_unique degree_budget hu hφ.1 hφ.2.1 h_ne_zero_999 h_loc_9372 h_mem_2487 h_loc_20278
      have hdiff := x_pow_dvd_eval_sub (j₀ : K) huniq A
      have hfin : (X : K⟦X⟧) ^ (M + 1) ∣
          power_series_eval (j₀ : K) ψ A - (power_series_eval (j₀ : K) ψ A - power_series_eval (j₀ : K) φ A) :=
        dvd_sub ((pow_dvd_pow X (by omega)).trans h_loc_23242) ((pow_dvd_pow X (by omega)).trans hdiff)
      simpa using hfin
    have szp_100 : ∀ n, (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1 + n) ∣ power_series_eval (j₀ : K) φ A := by
      intro n
      induction n with
      | zero => simpa using hdvd
      | succ n ih => simpa [add_assoc] using step _ (by omega) ih
    ext n
    have := PowerSeries.X_pow_dvd_iff.mp (szp_100 n)
    simpa using this n (by omega)
  · have hres := eval_differential_residual A (j₀ : K) φ hdvd
    rw [h_mem_2487, mul_zero, zero_sub, dvd_neg] at hres
    have := helim hpos hB (transformed_degree_bound exists_weighted_homogeneous_monic_relation)
      ((pow_dvd_pow X (Nat.sub_le _ 3)).trans hdvd) hres
    have h3 : 3 ≤ 60 * δ ^ 2 + 1 := by nlinarith
    zify [h3] at this
    nlinarith

end Corollaries_1
