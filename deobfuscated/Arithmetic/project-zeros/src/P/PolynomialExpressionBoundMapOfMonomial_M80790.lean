module
public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FilteredRationalSections

variable {k : Type} [Field k] {ι : Type}

def exists_column_choice_for_det_product (b : OnePoint k) (D : ℕ) (q : k[X]) : k[X] := b.elim (reflect D q) fun c => q.comp (X + C c)
def polynomial_expression_bound_map_of_monomials (b : OnePoint k) : k[X] := b.elim 1 fun c => X - C c
def point_factor (b : OnePoint k) (e : ℕ) : k[X] := b.elim (X ^ e) fun _ => 1
def padic_matrix_polynomial_condition (b : OnePoint k) (D m : ℕ) (q : k[X]) : Prop := X ^ m ∣ exists_column_choice_for_det_product b D q

theorem choice_infty_eq_reflect (D : ℕ) (q : k[X]) : exists_column_choice_for_det_product OnePoint.infty D q = reflect D q := rfl
theorem translate_at_finite_point (c : k) (D : ℕ) (q : k[X]) : exists_column_choice_for_det_product (c : OnePoint k) D q = q.comp (X + C c) := rfl
theorem fraction_generators_infty : polynomial_expression_bound_map_of_monomials (OnePoint.infty : OnePoint k) = 1 := rfl
theorem linear_factor_coe (c : k) : polynomial_expression_bound_map_of_monomials (c : OnePoint k) = X - C c := rfl

theorem local_transform_zero (b : OnePoint k) (D : ℕ) : exists_column_choice_for_det_product b D (0 : k[X]) = 0 := by
  induction b using OnePoint.rec <;> simp only [choice_infty_eq_reflect, translate_at_finite_point, reflect_zero, zero_comp]

theorem point_closure_subset_closed (b : OnePoint k) (D : ℕ) (p q : k[X]) : exists_column_choice_for_det_product b D (p - q) = exists_column_choice_for_det_product b D p - exists_column_choice_for_det_product b D q := by
  induction b using OnePoint.rec <;> simp only [choice_infty_eq_reflect, translate_at_finite_point, reflect_sub, sub_comp]

theorem column_choice_const_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : exists_column_choice_for_det_product b D (C a * q) = C a * exists_column_choice_for_det_product b D q := by
  induction b using OnePoint.rec <;>
    simp only [choice_infty_eq_reflect, translate_at_finite_point, reflect_C_mul, mul_comp, C_comp]

theorem graded_column_choice_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    exists_column_choice_for_det_product b (D + E) (p * q) = exists_column_choice_for_det_product b D p * exists_column_choice_for_det_product b E q := by
  induction b using OnePoint.rec <;> simp only [choice_infty_eq_reflect, translate_at_finite_point, reflect_mul p q hp hq, mul_comp]

theorem valuation_eq_one_of_compatible (b : OnePoint k) : exists_column_choice_for_det_product b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec <;> simp only [choice_infty_eq_reflect, translate_at_finite_point, reflect_one, pow_zero, one_comp]

theorem column_choice_pow (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    exists_column_choice_for_det_product b m (p ^ m) = exists_column_choice_for_det_product b 1 p ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, valuation_eq_one_of_compatible]
  | succ m ih =>
    rw [pow_succ, pow_succ, graded_column_choice_mul b (natDegree_pow_le_of_le m hp |>.trans (by rw [mul_one])) hp, ih]

theorem monic_linear_point_factor (b : OnePoint k) : (polynomial_expression_bound_map_of_monomials b).Monic := by
  induction b using OnePoint.rec <;> [exact monic_one; exact monic_X_sub_C _]

theorem linear_fraction_nat_degree_le_one (b : OnePoint k) : (polynomial_expression_bound_map_of_monomials b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;>
    simp only [fraction_generators_infty, linear_factor_coe, natDegree_one, natDegree_X_sub_C, zero_le_one, le_refl]

theorem nat_degree_linear_factor_pow_le (b : OnePoint k) (m : ℕ) : (polynomial_expression_bound_map_of_monomials b ^ m).natDegree ≤ m := by
  simpa using natDegree_pow_le_of_le m (linear_fraction_nat_degree_le_one b)

theorem local_transform_linear_factor (b : OnePoint k) : exists_column_choice_for_det_product b 1 (polynomial_expression_bound_map_of_monomials b) = X := by
  induction b using OnePoint.rec <;>
    simp only [fraction_generators_infty, linear_factor_coe, choice_infty_eq_reflect, translate_at_finite_point, reflect_one, pow_one, sub_comp, X_comp, C_comp,
      add_sub_cancel_right]

theorem nat_degree_point_factor_le (b : OnePoint k) (e : ℕ) : (point_factor b e).natDegree ≤ e := by
  induction b using OnePoint.rec <;>
    [exact natDegree_X_pow_le e; exact (natDegree_one (R := k)).trans_le (Nat.zero_le e)]

theorem point_factor_normalization (b : OnePoint k) (e : ℕ) : exists_column_choice_for_det_product b e (point_factor b e) = 1 := by
  induction b using OnePoint.rec with
  | infty =>
    show reflect e (X ^ e) = 1
    rw [reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
  | coe c => exact one_comp

theorem coprime_transform_of_ne {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (exists_column_choice_for_det_product b' 1 (polynomial_expression_bound_map_of_monomials b)) := by
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => rw [fraction_generators_infty, translate_at_finite_point, one_comp]; exact isCoprime_one_right
  | coe c =>
    induction b' using OnePoint.rec with
    | infty =>
      have hX : reflect 1 (X : k[X]) = 1 := by
        rw [← pow_one (X : k[X]), reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero]
      rw [linear_factor_coe, choice_infty_eq_reflect, reflect_sub, reflect_C, hX]
      exact ⟨C c, 1, by ring⟩
    | coe c' =>
      have hd : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      rw [linear_factor_coe, translate_at_finite_point, sub_comp, X_comp, C_comp]
      refine ⟨-C (c' - c)⁻¹, C (c' - c)⁻¹, ?_⟩
      have e : -C (c' - c)⁻¹ * X + C (c' - c)⁻¹ * (X + C c' - C c) = C ((c' - c)⁻¹ * (c' - c)) := by
        simp only [C_mul, C_sub]; ring
      rw [e, inv_mul_cancel₀ hd, C_1]

theorem padic_condition_zero (b : OnePoint k) (D : ℕ) (q : k[X]) : padic_matrix_polynomial_condition b D 0 q := by
  rw [padic_matrix_polynomial_condition, pow_zero]; exact one_dvd _

theorem eq_zero_of_valuation_independence (b : OnePoint k) (D m : ℕ) : padic_matrix_polynomial_condition b D m (0 : k[X]) := by
  rw [padic_matrix_polynomial_condition, local_transform_zero]; exact dvd_zero _

theorem padic_matrix_polynomial_condition.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : padic_matrix_polynomial_condition b D m q) (hm : m' ≤ m) :
    padic_matrix_polynomial_condition b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem padic_matrix_polynomial_condition.fg_adjoin_and_is_transcendence_basis {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b D m q) :
    padic_matrix_polynomial_condition b D m (p - q) := by
  rw [padic_matrix_polynomial_condition, point_closure_subset_closed]; exact dvd_sub hp hq

theorem padic_matrix_polynomial_condition.bound_const_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : padic_matrix_polynomial_condition b D m q) : padic_matrix_polynomial_condition b D m (C a * q) := by
  rw [padic_matrix_polynomial_condition, column_choice_const_mul]; exact hq.mul_left _

theorem padic_matrix_polynomial_condition.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b E m' q) : padic_matrix_polynomial_condition b (D + E) (m + m') (p * q) := by
  rw [padic_matrix_polynomial_condition, graded_column_choice_mul b dp dq, pow_add]; exact mul_dvd_mul hp hq

theorem prime_power_vanishing_at_point (b : OnePoint k) (m : ℕ) : padic_matrix_polynomial_condition b m m (polynomial_expression_bound_map_of_monomials b ^ m) := by
  rw [padic_matrix_polynomial_condition, column_choice_pow b (linear_fraction_nat_degree_le_one b), local_transform_linear_factor]

private theorem place_order_infty (D : ℕ) (q : k[X]) : finite_place_order OnePoint.infty D q = D - q.natDegree := rfl
private theorem place_order_coe (c : k) (D : ℕ) (q : k[X]) : finite_place_order (c : OnePoint k) D q = rootMultiplicity c q := rfl
private theorem comp_dvd_comp {p q : k[X]} (r : k[X]) (h : p ∣ q) : p.comp r ∣ q.comp r := by
  obtain ⟨s, rfl⟩ := h; exact ⟨s.comp r, mul_comp p s r⟩

theorem padic_polynomial_condition_iff_le_order {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    padic_matrix_polynomial_condition b D m q ↔ m ≤ finite_place_order b D q := by
  induction b using OnePoint.rec with
  | infty =>
    rw [padic_matrix_polynomial_condition, choice_infty_eq_reflect, place_order_infty, X_pow_dvd_iff]
    constructor
    · intro H
      by_contra hlt
      have h1 := H (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at h1
      exact h0 (leadingCoeff_eq_zero.1 h1)
    · intro H d hd
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    rw [padic_matrix_polynomial_condition, translate_at_finite_point, place_order_coe, le_rootMultiplicity_iff h0]
    constructor
    · intro H
      have h1 := comp_dvd_comp (X - C c) H
      simpa [comp_assoc, X_pow_comp] using h1
    · intro H
      have h1 := comp_dvd_comp (X + C c) H
      simpa [pow_comp] using h1

theorem pullback_place_iff {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    padic_matrix_polynomial_condition b D m q ↔ q = 0 ∨ m ≤ finite_place_order b D q := by
  by_cases h0 : q = 0
  · subst h0; simp only [true_or, iff_true]; exact eq_zero_of_valuation_independence b D m
  · simp only [h0, false_or]; exact padic_polynomial_condition_iff_le_order h0 hq

theorem one_point_order_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : finite_place_order b (D + E) (p * q) = finite_place_order b D p + finite_place_order b E q := by
  induction b using OnePoint.rec <;>
    simp only [place_order_infty, place_order_coe, natDegree_mul hp hq, rootMultiplicity_mul (mul_ne_zero hp hq)]
  omega

theorem padic_matrix_polynomial_condition.exists_scalar_sub_preserving_order {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b D m q)
    (hp' : ¬ padic_matrix_polynomial_condition b D (m + 1) p) : ∃ a : k, padic_matrix_polynomial_condition b D (m + 1) (q - C a * p) := by
  obtain ⟨p', f670928⟩ := hp
  obtain ⟨q', eq⟩ := hq
  have h0 : p'.coeff 0 ≠ 0 := fun h => hp' (by rw [padic_matrix_polynomial_condition, f670928, pow_succ]; exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q'.coeff 0 / p'.coeff 0, ?_⟩
  have hx : X ∣ q' - C (q'.coeff 0 / p'.coeff 0) * p' := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h0, sub_self]
  rw [padic_matrix_polynomial_condition, point_closure_subset_closed, column_choice_const_mul, f670928, eq, pow_succ,
    show X ^ m * q' - C (q'.coeff 0 / p'.coeff 0) * (X ^ m * p') =
      X ^ m * (q' - C (q'.coeff 0 / p'.coeff 0) * p') by ring]
  exact mul_dvd_mul_left _ hx

theorem padic_matrix_polynomial_condition.exists_rational_derivation_eigenvalue {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : padic_matrix_polynomial_condition b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = polynomial_expression_bound_map_of_monomials b ^ m * r := by
  have hm := (padic_polynomial_condition_iff_le_order h0 hq).1 h
  induction b using OnePoint.rec with
  | infty =>
    rw [place_order_infty] at hm
    exact ⟨D - m, q, by omega, by omega, by rw [fraction_generators_infty, one_pow, one_mul]⟩
  | coe c =>
    rw [place_order_coe, le_rootMultiplicity_iff h0] at hm
    obtain ⟨r, rfl⟩ := hm
    have hr : r ≠ 0 := right_ne_zero_of_mul h0
    have hd := natDegree_mul (pow_ne_zero m (X_sub_C_ne_zero c)) hr
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
    exact ⟨D - m, r, by omega, by omega, by rw [linear_factor_coe]⟩

theorem padic_matrix_polynomial_condition.cancel_distinct_linear_factor {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : padic_matrix_polynomial_condition b' (m + e) m' (polynomial_expression_bound_map_of_monomials b ^ m * r)) : padic_matrix_polynomial_condition b' e m' r := by
  rw [padic_matrix_polynomial_condition, graded_column_choice_mul b' (nat_degree_linear_factor_pow_le b m) hr, column_choice_pow b' (linear_fraction_nat_degree_le_one b)] at h
  exact ((coprime_transform_of_ne hb).pow).dvd_of_dvd_mul_left h

def projective_factor_product (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, polynomial_expression_bound_map_of_monomials (b v) ^ m v

theorem projective_factor_product_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : projective_factor_product m N b ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monic_linear_point_factor (b v)).ne_zero

theorem nat_degree_factor_product_le (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (projective_factor_product m N b).natDegree ≤ ∑ v ∈ N, m v := by
  exact le_trans (natDegree_prod_le N _) (Finset.sum_le_sum fun v _ => nat_degree_linear_factor_pow_le (b v) (m v))

theorem projective_factor_product_double (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    projective_factor_product (fun v => 2 * n v) N b = weighted_root_polynomial n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => exact one_pow _
  | coe c => rfl

theorem padic_condition_factor_product (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (wed_100 : v ∈ N) :
    padic_matrix_polynomial_condition (b v) (∑ w ∈ N, m w) (m v) (projective_factor_product m N b) := by
  classical
  have h := padic_matrix_polynomial_condition.mul (nat_degree_linear_factor_pow_le (b v) (m v)) (nat_degree_factor_product_le m (N.erase v) b) (prime_power_vanishing_at_point (b v) (m v))
    (padic_condition_zero (b v) _ (projective_factor_product m (N.erase v) b))
  rwa [add_zero, Finset.add_sum_erase N m wed_100, projective_factor_product, Finset.mul_prod_erase N (fun w => polynomial_expression_bound_map_of_monomials (b w) ^ m w) wed_100] at h

theorem exists_projective_factorization (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = projective_factor_product m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [projective_factor_product]⟩
  | insert a s ha ih =>
    obtain ⟨e1, r1, hD, hr1, rfl⟩ := (h a (Finset.mem_insert_self a s)).exists_rational_derivation_eigenvalue h0 hq
    have hb' : Set.InjOn b s := hb.mono (by simp)
    have h1 : ∀ w ∈ s, padic_matrix_polynomial_condition (b w) e1 (m w) r1 := fun w hw => by
      have eva_108 : b a ≠ b w := fun e => ha (by
        rw [hb (by simp) (by simp [hw]) e]; exact hw)
      have := h w (Finset.mem_insert_of_mem hw)
      rw [hD] at this
      exact padic_matrix_polynomial_condition.cancel_distinct_linear_factor eva_108 hr1 this
    obtain ⟨e, r, he, hr, rfl⟩ := ih hb' (right_ne_zero_of_mul h0) hr1 h1
    refine ⟨e, r, by rw [Finset.sum_insert ha]; omega, hr, ?_⟩
    simp only [projective_factor_product, Finset.prod_insert ha, mul_assoc]

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
