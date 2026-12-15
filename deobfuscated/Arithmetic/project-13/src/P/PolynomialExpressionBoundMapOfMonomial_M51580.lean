module

public import P.TangentMinorCrossIdentity_M64412

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def gram_form_eq_quadratic_of_sum (D : ℕ) (q : k[X]) (x y : A) : A := MvPolynomial.aeval ![x, y] (q.homogenize D)

theorem gram_form_basis_expansion (D : ℕ) (q : k[X]) (x y : A) :
    gram_form_eq_quadratic_of_sum D q x y = ∑ i ∈ Finset.range (D + 1), algebraMap k A (q.coeff i) * x ^ i * y ^ (D - i) := by
  rw [gram_form_eq_quadratic_of_sum, homogenize, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]

theorem form_add_period (D : ℕ) (p q : k[X]) (x y : A) : gram_form_eq_quadratic_of_sum D (p + q) x y = gram_form_eq_quadratic_of_sum D p x y + gram_form_eq_quadratic_of_sum D q x y := by
  simp [gram_form_eq_quadratic_of_sum]

theorem gram_form_sub (D : ℕ) (p q : k[X]) (x y : A) : gram_form_eq_quadratic_of_sum D (p - q) x y = gram_form_eq_quadratic_of_sum D p x y - gram_form_eq_quadratic_of_sum D q x y := by
  simp [gram_form_eq_quadratic_of_sum]

theorem gram_form_constant_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    gram_form_eq_quadratic_of_sum D (C c * q) x y = algebraMap k A c * gram_form_eq_quadratic_of_sum D q x y := by
  simp [gram_form_eq_quadratic_of_sum]

theorem transpose_mul_block_diagonal {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    gram_form_eq_quadratic_of_sum D (∑ i ∈ s, q i) x y = ∑ i ∈ s, gram_form_eq_quadratic_of_sum D (q i) x y := by
  simp [gram_form_eq_quadratic_of_sum, homogenize_finsetSum]

theorem gram_form_ones_eq_zero (D : ℕ) (x y : A) : gram_form_eq_quadratic_of_sum D (1 : k[X]) x y = y ^ D := by
  simp [gram_form_eq_quadratic_of_sum]

theorem homogenize_mul_1 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    gram_form_eq_quadratic_of_sum (D + E) (p * q) x y = gram_form_eq_quadratic_of_sum D p x y * gram_form_eq_quadratic_of_sum E q x y := by
  simp [gram_form_eq_quadratic_of_sum, homogenize_mul p q hp hq]

theorem nat_degree_pow_le_of_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n hL

theorem projective_image_polynomial_criterion {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    gram_form_eq_quadratic_of_sum n (L ^ n) x y = gram_form_eq_quadratic_of_sum 1 L x y ^ n := by
  induction n with
  | zero => simp [gram_form_ones_eq_zero]
  | succ n ih => rw [pow_succ, homogenize_mul_1 (nat_degree_pow_le_of_linear hL n) hL, ih, pow_succ]

theorem homogenize_linear_eval (a b : k) (x y : A) :
    gram_form_eq_quadratic_of_sum 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [gram_form_eq_quadratic_of_sum]

theorem homogenize_smul_1 (D : ℕ) (q : k[X]) (c x y : A) : gram_form_eq_quadratic_of_sum D q (c * x) (c * y) = c ^ D * gram_form_eq_quadratic_of_sum D q x y := by
  rw [gram_form_basis_expansion, gram_form_basis_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left]
  ring

theorem homogenize_x_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : gram_form_eq_quadratic_of_sum D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem homogenize_eval_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : gram_form_eq_quadratic_of_sum D q v 1 = q.eval v := by
  rw [gram_form_eq_quadratic_of_sum, aeval_homogenize_of_eq_one hq _ (by simp)]
  simp

theorem homogenize_one_zero (D : ℕ) (q : k[X]) : gram_form_eq_quadratic_of_sum D q (1 : k) 0 = q.coeff D := by
  rw [gram_form_basis_expansion, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have : D - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
    simp [this]

theorem nat_degree_gram_form_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (gram_form_eq_quadratic_of_sum D q L L').natDegree ≤ D := by
  rw [gram_form_basis_expansion]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [mul_assoc, algebraMap_eq]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := nat_degree_pow_le_of_linear hL i
  have h₂ := nat_degree_pow_le_of_linear hL' (D - i)
  omega

theorem homogenize_linear_substitution (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    gram_form_eq_quadratic_of_sum D (gram_form_eq_quadratic_of_sum D q L L') x y = gram_form_eq_quadratic_of_sum D q (gram_form_eq_quadratic_of_sum 1 L x y) (gram_form_eq_quadratic_of_sum 1 L' x y) := by
  rw [gram_form_basis_expansion D q L L', transpose_mul_block_diagonal, gram_form_basis_expansion D q]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.add_sub_cancel_left, mul_assoc, algebraMap_eq, gram_form_constant_mul,
    homogenize_mul_1 (nat_degree_pow_le_of_linear hL i) (nat_degree_pow_le_of_linear hL' j), projective_image_polynomial_criterion hL, projective_image_polynomial_criterion hL',
    mul_assoc]

def base_bound_of_witness (s : OnePoint k) : k := s.elim 1 id
def filtered_coefficient_height_estimate (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := gram_form_eq_quadratic_of_sum D q (base_bound_of_witness s) (filtered_coefficient_height_estimate s)
def polynomial_expression_bound_map_of_monomials (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_degree_le_pair_index (f g : k[X]) : f.natDegree ≤ polynomial_pair_index f g := le_max_left _ _

theorem nat_degree_right_le_pair_index (f g : k[X]) : g.natDegree ≤ polynomial_pair_index f g := le_max_right _ _

theorem value_at_infinity_eq_coeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := homogenize_one_zero D q

theorem val_eq_hom {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := homogenize_eval_one hq v

theorem nat_degree_linear_factor_le_one (s : OnePoint k) : (polynomial_expression_bound_map_of_monomials s).natDegree ≤ 1 := by
  cases s <;> simp [polynomial_expression_bound_map_of_monomials]

theorem rotated_pair_ne_zero (s : OnePoint k) : polynomial_expression_bound_map_of_monomials s ≠ 0 := by
  cases s <;> simp [polynomial_expression_bound_map_of_monomials, X_sub_C_ne_zero]

theorem linear_generator_vanishes (s : OnePoint k) : val 1 (polynomial_expression_bound_map_of_monomials s) s = 0 := by
  cases s with
  | infty => simp [value_at_infinity_eq_coeff, polynomial_expression_bound_map_of_monomials, coeff_one]
  | coe v => rw [val_eq_hom (nat_degree_linear_factor_le_one _)]; simp [polynomial_expression_bound_map_of_monomials]

theorem linear_eq_mul_generator_of_vanishing {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * polynomial_expression_bound_map_of_monomials s := by
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hL
  cases s with
  | infty => exact ⟨b, by simpa [val, homogenize_linear_eval, base_bound_of_witness, filtered_coefficient_height_estimate, polynomial_expression_bound_map_of_monomials] using h⟩
  | coe v =>
    have hb : b = -(a * v) := by
      simp only [val, homogenize_linear_eval, base_bound_of_witness, filtered_coefficient_height_estimate, OnePoint.elim_some, id, Algebra.algebraMap_self_apply] at h
      linear_combination h
    exact ⟨a, by simp [hb, polynomial_expression_bound_map_of_monomials, sub_eq_add_neg, mul_add]⟩

theorem generator_coprime_of_nonvanishing {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (polynomial_expression_bound_map_of_monomials s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_eq_hom hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem projective_evaluation_eq_linear_form (l : OnePoint k) (f g : k[X]) : projective_polynomial_combination l f g = gram_form_eq_quadratic_of_sum 1 (polynomial_expression_bound_map_of_monomials l) g f := by
  cases l <;> simp [projective_polynomial_combination, polynomial_expression_bound_map_of_monomials, gram_form_eq_quadratic_of_sum]

theorem rational_map_fixed_point (f g : k[X]) (s : OnePoint k) :
    rational_map_apply f g s = tangent_minor_cross_identity (val (polynomial_pair_index f g) f s) (val (polynomial_pair_index f g) g s) := by
  cases s with
  | infty => simp [rational_map_apply, value_at_infinity_eq_coeff]
  | coe v => rw [val_eq_hom (nat_degree_le_pair_index f g), val_eq_hom (nat_degree_right_le_pair_index f g)]; rfl

theorem exists_projective_factorization_2 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ finite_place_order b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = polynomial_expression_bound_map_of_monomials b ^ m * r := by
  cases b with
  | infty =>
    simp only [finite_place_order, polynomial_expression_bound_map_of_monomials, OnePoint.elim_infty, one_pow, one_mul]
    constructor
    · intro h
      exact ⟨D - m, q, by omega, by omega, rfl⟩
    · rintro ⟨E, r, rfl, hr, rfl⟩
      omega
  | coe v =>
    simp only [finite_place_order, polynomial_expression_bound_map_of_monomials, OnePoint.elim_some]
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr : r ≠ 0 := right_ne_zero_of_mul h₀
      rw [natDegree_mul (left_ne_zero_of_mul h₀) hr, natDegree_pow, natDegree_X_sub_C, mul_one] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, rfl⟩
      exact dvd_mul_right _ _

theorem finite_order_const_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    finite_place_order b D (C c * q) = finite_place_order b D q := by
  cases b with
  | infty => simp [finite_place_order, natDegree_C_mul hc]
  | coe v =>
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · simp [finite_place_order, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq)]

theorem polynomial_pair_not_both_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomial_pair_index f g) f s ≠ 0 ∨ val (polynomial_pair_index f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [value_at_infinity_eq_coeff, value_at_infinity_eq_coeff]
    by_contra hc
    push Not at hc
    have key : ∀ {p : k[X]} {D : ℕ}, p.natDegree ≤ D → p.coeff D = 0 → p = 0 ∨ p.natDegree < D :=
      fun {p D} hp h0 => hp.eq_or_lt.imp_left fun e => leadingCoeff_eq_zero.mp (by rw [leadingCoeff, e, h0])
    have eva_108 := h.ne_zero_or_ne_zero
    rcases key (le_max_left _ _) hc.1 with hf | hf <;> rcases key (le_max_right _ _) hc.2 with hg | hg <;>
      simp_all [polynomial_pair_index]
    omega
  | coe v =>
    rw [val_eq_hom (nat_degree_le_pair_index f g), val_eq_hom (nat_degree_right_le_pair_index f g)]
    exact aeval_ne_zero_of_isCoprime h v

theorem pair_index_eq_of_nonzero_at_infty {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : polynomial_pair_index f g = D := by
  rw [value_at_infinity_eq_coeff, value_at_infinity_eq_coeff] at h
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h
  · exact le_max_of_le_left (le_natDegree_of_ne_zero h)
  · exact le_max_of_le_right (le_natDegree_of_ne_zero h)

theorem coordinate_mul_eval_eq_eval {c : k} (hc : c ≠ 0) (x y : k) : tangent_minor_cross_identity (c * x) (c * y) = tangent_minor_cross_identity x y := by
  by_cases hx : x = 0 <;> simp [tangent_minor_cross_identity, hc, hx, mul_div_mul_left _ _ hc]

theorem exists_projective_scalar {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * base_bound_of_witness (tangent_minor_cross_identity x y) ∧ x = c * filtered_coefficient_height_estimate (tangent_minor_cross_identity x y) := by
  by_cases hx : x = 0
  · exact ⟨y, h.resolve_left (not_not.mpr hx), by simp [tangent_minor_cross_identity, hx, base_bound_of_witness], by simp [tangent_minor_cross_identity, hx, filtered_coefficient_height_estimate]⟩
  · exact ⟨x, hx, by simp [tangent_minor_cross_identity, hx, base_bound_of_witness, mul_div_cancel₀], by simp [tangent_minor_cross_identity, hx, filtered_coefficient_height_estimate]⟩

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4
