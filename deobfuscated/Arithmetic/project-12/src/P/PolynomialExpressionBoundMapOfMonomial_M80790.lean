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
  induction b using OnePoint.rec with
  | infty => simp [choice_infty_eq_reflect]
  | coe c => simp [translate_at_finite_point]

theorem point_closure_subset_closed (b : OnePoint k) (D : ℕ) (p q : k[X]) : exists_column_choice_for_det_product b D (p - q) = exists_column_choice_for_det_product b D p - exists_column_choice_for_det_product b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [choice_infty_eq_reflect, reflect_sub]
  | coe c => simp only [translate_at_finite_point, sub_comp]

theorem column_choice_const_mul (b : OnePoint k) (D : ℕ) (a : k) (q : k[X]) : exists_column_choice_for_det_product b D (C a * q) = C a * exists_column_choice_for_det_product b D q := by
  induction b using OnePoint.rec with
  | infty => simp only [choice_infty_eq_reflect, reflect_C_mul]
  | coe c => simp only [translate_at_finite_point, mul_comp, C_comp]

theorem graded_column_choice_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    exists_column_choice_for_det_product b (D + E) (p * q) = exists_column_choice_for_det_product b D p * exists_column_choice_for_det_product b E q := by
  induction b using OnePoint.rec with
  | infty => exact reflect_mul p q hp hq
  | coe c => simp only [translate_at_finite_point, mul_comp]

theorem valuation_eq_one_of_compatible (b : OnePoint k) : exists_column_choice_for_det_product b 0 (1 : k[X]) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [choice_infty_eq_reflect]
  | coe c => simp [translate_at_finite_point]

theorem column_choice_pow (b : OnePoint k) {p : k[X]} (hp : p.natDegree ≤ 1) (m : ℕ) :
    exists_column_choice_for_det_product b m (p ^ m) = exists_column_choice_for_det_product b 1 p ^ m := by
  induction m with
  | zero => simp [valuation_eq_one_of_compatible]
  | succ m ih =>
    have hm : (p ^ m).natDegree ≤ m := natDegree_pow_le.trans (by nlinarith)
    rw [pow_succ, graded_column_choice_mul b hm hp, ih, pow_succ]

theorem monic_linear_point_factor (b : OnePoint k) : (polynomial_expression_bound_map_of_monomials b).Monic := by
  induction b using OnePoint.rec with
  | infty => exact monic_one
  | coe c => exact monic_X_sub_C c

theorem linear_fraction_nat_degree_le_one (b : OnePoint k) : (polynomial_expression_bound_map_of_monomials b).natDegree ≤ 1 := by
  induction b using OnePoint.rec with
  | infty => simp [fraction_generators_infty]
  | coe c => simp [linear_factor_coe]

theorem nat_degree_linear_factor_pow_le (b : OnePoint k) (m : ℕ) : (polynomial_expression_bound_map_of_monomials b ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by have := linear_fraction_nat_degree_le_one b; nlinarith)

theorem local_transform_linear_factor (b : OnePoint k) : exists_column_choice_for_det_product b 1 (polynomial_expression_bound_map_of_monomials b) = X := by
  induction b using OnePoint.rec with
  | infty => simp [choice_infty_eq_reflect, fraction_generators_infty]
  | coe c => simp [translate_at_finite_point, linear_factor_coe]

theorem nat_degree_point_factor_le (b : OnePoint k) (e : ℕ) : (point_factor b e).natDegree ≤ e := by
  induction b using OnePoint.rec with
  | infty => simp [point_factor]
  | coe c => simp [point_factor]

theorem point_factor_normalization (b : OnePoint k) (e : ℕ) : exists_column_choice_for_det_product b e (point_factor b e) = 1 := by
  induction b using OnePoint.rec with
  | infty => simp [choice_infty_eq_reflect, point_factor, reflect_monomial]
  | coe c => simp [translate_at_finite_point, point_factor]

theorem coprime_transform_of_ne {b b' : OnePoint k} (h : b ≠ b') : IsCoprime X (exists_column_choice_for_det_product b' 1 (polynomial_expression_bound_map_of_monomials b)) := by
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  induction b using OnePoint.rec with
  | infty =>
    induction b' using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe c' => simp [translate_at_finite_point, fraction_generators_infty]
  | coe c =>
    induction b' using OnePoint.rec with
    | infty => simp [choice_infty_eq_reflect, linear_factor_coe]
    | coe c' =>
      have hc : c' - c ≠ 0 := sub_ne_zero.2 fun e => h (by rw [e])
      simpa [translate_at_finite_point, linear_factor_coe] using hc

theorem padic_condition_zero (b : OnePoint k) (D : ℕ) (q : k[X]) : padic_matrix_polynomial_condition b D 0 q := by simp [padic_matrix_polynomial_condition]

theorem eq_zero_of_valuation_independence (b : OnePoint k) (D m : ℕ) : padic_matrix_polynomial_condition b D m (0 : k[X]) := by simp [padic_matrix_polynomial_condition, local_transform_zero]

theorem padic_matrix_polynomial_condition.mono {b : OnePoint k} {D m m' : ℕ} {q : k[X]} (h : padic_matrix_polynomial_condition b D m q) (hm : m' ≤ m) : padic_matrix_polynomial_condition b D m' q :=
  (pow_dvd_pow X hm).trans h

theorem padic_matrix_polynomial_condition.fg_adjoin_and_is_transcendence_basis {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b D m q) :
    padic_matrix_polynomial_condition b D m (p - q) := by
  rw [padic_matrix_polynomial_condition, point_closure_subset_closed]
  exact dvd_sub hp hq

theorem padic_matrix_polynomial_condition.bound_const_mul {b : OnePoint k} {D m : ℕ} {q : k[X]} (a : k) (hq : padic_matrix_polynomial_condition b D m q) : padic_matrix_polynomial_condition b D m (C a * q) := by
  rw [padic_matrix_polynomial_condition, column_choice_const_mul]
  exact Dvd.dvd.mul_left hq _

theorem padic_matrix_polynomial_condition.mul {b : OnePoint k} {D E m m' : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b E m' q) : padic_matrix_polynomial_condition b (D + E) (m + m') (p * q) := by
  rw [padic_matrix_polynomial_condition, graded_column_choice_mul b dp dq, pow_add]
  exact mul_dvd_mul hp hq

theorem prime_power_vanishing_at_point (b : OnePoint k) (m : ℕ) : padic_matrix_polynomial_condition b m m (polynomial_expression_bound_map_of_monomials b ^ m) := by
  rw [padic_matrix_polynomial_condition, column_choice_pow b (linear_fraction_nat_degree_le_one b), local_transform_linear_factor]

theorem padic_polynomial_condition_iff_le_order {b : OnePoint k} {D m : ℕ} {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) :
    padic_matrix_polynomial_condition b D m q ↔ m ≤ finite_place_order b D q := by
  induction b using OnePoint.rec with
  | infty =>
    change X ^ m ∣ reflect D q ↔ m ≤ D - q.natDegree
    rw [X_pow_dvd_iff]
    constructor
    · intro h
      by_contra hm
      have hc := h (D - q.natDegree) (by omega)
      rw [coeff_reflect, revAt_le (by omega), Nat.sub_sub_self hq] at hc
      exact h0 (leadingCoeff_eq_zero.1 hc)
    · intro h j hj
      rw [coeff_reflect, revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  | coe c =>
    change X ^ m ∣ q.comp (X + C c) ↔ m ≤ rootMultiplicity c q
    rw [le_rootMultiplicity_iff h0, X_sub_C_pow_dvd_iff]

theorem pullback_place_iff {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) :
    padic_matrix_polynomial_condition b D m q ↔ q = 0 ∨ m ≤ finite_place_order b D q := by
  by_cases h0 : q = 0
  · simp [h0, eq_zero_of_valuation_independence]
  · simp [h0, padic_polynomial_condition_iff_le_order h0 hq]

theorem one_point_order_mul (b : OnePoint k) {D E : ℕ} {p q : k[X]} (dp : p.natDegree ≤ D) (dq : q.natDegree ≤ E)
    (hp : p ≠ 0) (hq : q ≠ 0) : finite_place_order b (D + E) (p * q) = finite_place_order b D p + finite_place_order b E q := by
  induction b using OnePoint.rec with
  | infty =>
    change D + E - (p * q).natDegree = D - p.natDegree + (E - q.natDegree)
    rw [natDegree_mul hp hq]
    omega
  | coe c => exact rootMultiplicity_mul (mul_ne_zero hp hq)

theorem padic_matrix_polynomial_condition.exists_scalar_sub_preserving_order {b : OnePoint k} {D m : ℕ} {p q : k[X]} (hp : padic_matrix_polynomial_condition b D m p) (hq : padic_matrix_polynomial_condition b D m q)
    (hp' : ¬ padic_matrix_polynomial_condition b D (m + 1) p) : ∃ a : k, padic_matrix_polynomial_condition b D (m + 1) (q - C a * p) := by
  obtain ⟨p₁, f670928⟩ := hp
  obtain ⟨q₁, eq⟩ := hq
  have h1 : p₁.coeff 0 ≠ 0 := fun h => hp' (by
    rw [padic_matrix_polynomial_condition, f670928, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 h))
  refine ⟨q₁.coeff 0 / p₁.coeff 0, ?_⟩
  rw [padic_matrix_polynomial_condition, point_closure_subset_closed, column_choice_const_mul, f670928, eq, pow_succ, mul_left_comm, ← mul_sub]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ h1, sub_self]

theorem padic_matrix_polynomial_condition.exists_rational_derivation_eigenvalue {b : OnePoint k} {D m : ℕ} {q : k[X]} (h : padic_matrix_polynomial_condition b D m q) (h0 : q ≠ 0)
    (hq : q.natDegree ≤ D) : ∃ (e : ℕ) (r : k[X]), D = m + e ∧ r.natDegree ≤ e ∧ q = polynomial_expression_bound_map_of_monomials b ^ m * r := by
  rw [padic_polynomial_condition_iff_le_order h0 hq] at h
  induction b using OnePoint.rec with
  | infty =>
    change m ≤ D - q.natDegree at h
    exact ⟨D - m, q, by omega, by omega, by simp [fraction_generators_infty]⟩
  | coe c =>
    obtain ⟨r, hr⟩ := (le_rootMultiplicity_iff h0).1 h
    have hr0 : r ≠ 0 := fun e => h0 (by rw [hr, e, mul_zero])
    have hd : q.natDegree = m + r.natDegree := by
      rw [hr, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hr0, natDegree_pow, natDegree_X_sub_C, mul_one]
    exact ⟨D - m, r, by omega, by omega, hr⟩

theorem padic_matrix_polynomial_condition.cancel_distinct_linear_factor {b b' : OnePoint k} (hb : b ≠ b') {m e m' : ℕ} {r : k[X]} (hr : r.natDegree ≤ e)
    (h : padic_matrix_polynomial_condition b' (m + e) m' (polynomial_expression_bound_map_of_monomials b ^ m * r)) : padic_matrix_polynomial_condition b' e m' r := by
  rw [padic_matrix_polynomial_condition, graded_column_choice_mul b' (nat_degree_linear_factor_pow_le b m) hr, column_choice_pow b' (linear_fraction_nat_degree_le_one b)] at h
  exact (coprime_transform_of_ne hb).pow.dvd_of_dvd_mul_left h

def projective_factor_product (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] := ∏ v ∈ N, polynomial_expression_bound_map_of_monomials (b v) ^ m v

theorem projective_factor_product_ne_zero (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : projective_factor_product m N b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (monic_linear_point_factor (b v)).ne_zero

theorem nat_degree_factor_product_le (m : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    (projective_factor_product m N b).natDegree ≤ ∑ v ∈ N, m v :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => nat_degree_linear_factor_pow_le (b v) (m v))

theorem projective_factor_product_double (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) :
    projective_factor_product (fun v => 2 * n v) N b = weighted_root_polynomial n N b := by
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp [fraction_generators_infty]
  | coe c => simp [linear_factor_coe]

theorem padic_condition_factor_product (m : ι → ℕ) {N : Finset ι} (b : ι → OnePoint k) {v : ι} (wed_100 : v ∈ N) :
    padic_matrix_polynomial_condition (b v) (∑ w ∈ N, m w) (m v) (projective_factor_product m N b) := by
  classical
  rw [projective_factor_product, ← Finset.mul_prod_erase N _ wed_100, ← Finset.add_sum_erase N _ wed_100]
  exact padic_matrix_polynomial_condition.mul (m' := 0) (nat_degree_linear_factor_pow_le _ _) (nat_degree_factor_product_le m (N.erase v) b) (prime_power_vanishing_at_point _ _)
    (padic_condition_zero _ _ _)

theorem exists_projective_factorization (m : ι → ℕ) (b : ι → OnePoint k) (N : Finset ι) (hb : Set.InjOn b N) {D : ℕ}
    {q : k[X]} (h0 : q ≠ 0) (hq : q.natDegree ≤ D) (h : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) D (m v) q) :
    ∃ (e : ℕ) (r : k[X]), D = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧ q = projective_factor_product m N b * r := by
  classical
  induction N using Finset.induction_on generalizing D q with
  | empty => exact ⟨D, q, by simp, hq, by simp [projective_factor_product]⟩
  | insert v N wed_100 ih =>
    obtain ⟨e, r, rfl, hr, rfl⟩ := (h v (Finset.mem_insert_self v N)).exists_rational_derivation_eigenvalue h0 hq
    have eva_108 : ∀ w ∈ N, b v ≠ b w := fun w hw e =>
      wed_100 (hb (by simp) (by simp [hw]) e ▸ hw)
    obtain ⟨e', r', rfl, hr', rfl⟩ := ih (hb.mono (by simp)) (right_ne_zero_of_mul h0) hr
      fun w hw => (h w (Finset.mem_insert_of_mem hw)).cancel_distinct_linear_factor (eva_108 w hw) hr
    refine ⟨e', r', by rw [Finset.sum_insert wed_100, add_assoc], hr', ?_⟩
    rw [projective_factor_product, projective_factor_product, Finset.prod_insert wed_100, mul_assoc]

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
