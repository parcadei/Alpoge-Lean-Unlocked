import Mathlib
import P.ExistsCombinedThetaData_M07912

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMatrix_4.AnalyticDegreeBounds
open Finset LinearApproximation LinearApproximation.A Real
variable {g : ℕ}

theorem triangular_coordinate_bound {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IndicatorDecomposition g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (power_growth_estimate_of_le_pow : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |algebraic_dependence_over_tower Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, indexed_univariate_polynomial p t = X p) ∧ (∀ i, exists_continuous_polynomial_divided_difference i t = algebraic_dependence_over_tower Y i i) ∧ ∀ i j, i ≤ j → derivation_expansion_with_integral_remainder i j t = Y i j := by
  have w : ∀ i, d i - η ≤ algebraic_dependence_over_tower Y i i ∧ algebraic_dependence_over_tower Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have wei_121 : ∀ i, 0 < algebraic_dependence_over_tower Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then algebraic_dependence_over_tower Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = algebraic_dependence_over_tower Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * algebraic_dependence_over_tower Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨wei_121 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : BoundedCoefficientFamily g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / algebraic_dependence_over_tower Y p.1.1 p.1.1 / 2 - 1 else algebraic_dependence_over_tower Y p.1.1 p.1.2 / algebraic_dependence_over_tower Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, commute_or_bounded_common_multiple i t = D i / algebraic_dependence_over_tower Y i i := fun i => by
    have a := div_pos (D2 i).1 (wei_121 i)
    have b := (div_lt_iff₀ (wei_121 i)).2 (D2 i).2
    rw [commute_or_bounded_common_multiple, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [normalized_arctan_scaled_tan (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, eval_product_coeff_relation k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [coefficient_product_succ, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, exists_continuous_polynomial_divided_difference i t = algebraic_dependence_over_tower Y i i := fun i => by rw [exists_continuous_polynomial_divided_difference, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → exists_fixed_tripotent_of_idempotent i j t = algebraic_dependence_over_tower Y i j / algebraic_dependence_over_tower Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (wei_121 i).ne']; exact (exists_universal_support_polynomial t).one i
    · rw [exists_fixed_tripotent_of_idempotent, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine normalized_arctan_scaled_tan ?_
      have a := abs_sub_abs_le_abs_sub (algebraic_dependence_over_tower Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (wei_121 i), div_lt_one (wei_121 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (power_growth_estimate_of_le_pow i j l) (d0 i).le]
  refine ⟨t, fun p => normalized_arctan_scaled_tan (hX p), e1, fun i j hij => ?_⟩
  rw [derivation_expansion_with_integral_remainder, triangular_matrix_entry (exists_universal_support_polynomial t), e1, e2 i j hij, mul_div_cancel₀ _ (wei_121 i).ne', schur_entry_recursion, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (wei_121 k).ne', mul_div_assoc]

theorem direction_eq_zero_of_deriv_zero {a b : ℝ} (h : HasDerivAt (fun s : ℝ => exists_rational_intertwiner_of_weight_vanishing (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def lie_functional_bound (t ξ : BoundedCoefficientFamily g → ℝ) (f : Mie_100 (BoundedCoefficientFamily g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem eq_zero_of_vanishing_directional_derivatives {t ξ : BoundedCoefficientFamily g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => exists_combined_theta_data (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, lie_functional_bound t ξ f → lie_functional_bound t ξ f' → lie_functional_bound t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, lie_functional_bound t ξ f → (∀ x, f x ≠ 0) → lie_functional_bound t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → lie_functional_bound t ξ (derivation_expansion_with_integral_remainder i j) := fun i j l => by
    simpa [lie_functional_bound, exists_combined_theta_data, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, lie_functional_bound t ξ (exists_continuous_polynomial_divided_difference i) ∧ ∀ j, i ≤ j → lie_functional_bound t ξ (exists_fixed_tripotent_of_idempotent i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → lie_functional_bound t ξ fun x => exists_continuous_polynomial_divided_difference i x * exists_fixed_tripotent_of_idempotent i j x := fun j l => by
      have e : (fun x => exists_continuous_polynomial_divided_difference i x * exists_fixed_tripotent_of_idempotent i j x) = fun x => derivation_expansion_with_integral_remainder i j x - ∑ k ∈ Iio i, exists_continuous_polynomial_divided_difference k x * exists_fixed_tripotent_of_idempotent k i x * exists_fixed_tripotent_of_idempotent k j x :=
        funext fun x => by rw [derivation_expansion_with_integral_remainder, triangular_matrix_entry (exists_universal_support_polynomial x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, lie_functional_bound t ξ fun x => exists_continuous_polynomial_divided_difference k x * exists_fixed_tripotent_of_idempotent k i x * exists_fixed_tripotent_of_idempotent k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : lie_functional_bound t ξ (exists_continuous_polynomial_divided_difference i) := by simpa only [(exists_universal_support_polynomial _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((exists_uniform_section_bound _).pos i).ne'] using mul (inv b fun x => ((exists_uniform_section_bound x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, lie_functional_bound t ξ (eval_product_coeff_relation n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [exists_continuous_polynomial_divided_difference, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((exists_uniform_section_bound x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact direction_eq_zero_of_deriv_zero (a := t (.inl p)) (by
      simpa [exists_combined_theta_data, indexed_univariate_polynomial, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (eval_product_coeff_pos _ x).ne') (e (i + 1) i.2)
    simp only [coefficient_product_succ, inv_mul_cancel_left₀ (eval_product_coeff_pos _ _).ne', commute_or_bounded_common_multiple, dif_pos i.2] at r
    exact direction_eq_zero_of_deriv_zero (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [exists_fixed_tripotent_of_idempotent, dif_pos (show i < j from l)] at r
    exact direction_eq_zero_of_deriv_zero r

end PolynomialMatrix_4.AnalyticDegreeBounds
