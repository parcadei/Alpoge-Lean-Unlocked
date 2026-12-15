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
  simp only [gram_form_eq_quadratic_of_sum, homogenize, map_sum, MvPolynomial.aeval_monomial,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

theorem form_add_period (D : ℕ) (p q : k[X]) (x y : A) : gram_form_eq_quadratic_of_sum D (p + q) x y = gram_form_eq_quadratic_of_sum D p x y + gram_form_eq_quadratic_of_sum D q x y := by
  simp [gram_form_eq_quadratic_of_sum, homogenize_add]

theorem gram_form_sub (D : ℕ) (p q : k[X]) (x y : A) : gram_form_eq_quadratic_of_sum D (p - q) x y = gram_form_eq_quadratic_of_sum D p x y - gram_form_eq_quadratic_of_sum D q x y := by
  simp [gram_form_eq_quadratic_of_sum, homogenize_sub]

theorem gram_form_constant_mul (D : ℕ) (c : k) (q : k[X]) (x y : A) :
    gram_form_eq_quadratic_of_sum D (C c * q) x y = algebraMap k A c * gram_form_eq_quadratic_of_sum D q x y := by simp [gram_form_eq_quadratic_of_sum, homogenize_C_mul]

theorem transpose_mul_block_diagonal {ι : Type} (s : Finset ι) (D : ℕ) (q : ι → k[X]) (x y : A) :
    gram_form_eq_quadratic_of_sum D (∑ i ∈ s, q i) x y = ∑ i ∈ s, gram_form_eq_quadratic_of_sum D (q i) x y := by simp [gram_form_eq_quadratic_of_sum, homogenize_finsetSum]

theorem gram_form_ones_eq_zero (D : ℕ) (x y : A) : gram_form_eq_quadratic_of_sum D (1 : k[X]) x y = y ^ D := by simp [gram_form_eq_quadratic_of_sum, homogenize_one]

theorem homogenize_mul_1 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) (x y : A) :
    gram_form_eq_quadratic_of_sum (D + E) (p * q) x y = gram_form_eq_quadratic_of_sum D p x y * gram_form_eq_quadratic_of_sum E q x y := by
  rw [gram_form_eq_quadratic_of_sum, homogenize_mul _ _ hp hq, map_mul]; rfl

theorem nat_degree_pow_le_of_linear {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : (L ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left n hL)

theorem projective_image_polynomial_criterion {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) (x y : A) :
    gram_form_eq_quadratic_of_sum n (L ^ n) x y = gram_form_eq_quadratic_of_sum 1 L x y ^ n := by
  induction n with
  | zero => simp [gram_form_ones_eq_zero]
  | succ n ih => rw [pow_succ, homogenize_mul_1 (nat_degree_pow_le_of_linear hL n) hL, ih, pow_succ]

theorem homogenize_linear_eval (a b : k) (x y : A) :
    gram_form_eq_quadratic_of_sum 1 (C a * X + C b) x y = algebraMap k A a * x + algebraMap k A b * y := by
  simp [gram_form_basis_expansion, Finset.sum_range_succ, coeff_C, coeff_X]
  ring

theorem homogenize_smul_1 (D : ℕ) (q : k[X]) (c x y : A) : gram_form_eq_quadratic_of_sum D q (c * x) (c * y) = c ^ D * gram_form_eq_quadratic_of_sum D q x y := by
  rw [gram_form_basis_expansion, gram_form_basis_expansion, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_pow, mul_pow, ← pow_mul_pow_sub c (Finset.mem_range_succ_iff.mp hi)]
  ring

theorem homogenize_x_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : gram_form_eq_quadratic_of_sum D q X 1 = q :=
  aeval_homogenize_X_one q hq

theorem homogenize_eval_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : gram_form_eq_quadratic_of_sum D q v 1 = q.eval v := by
  rw [gram_form_eq_quadratic_of_sum, aeval_homogenize_of_eq_one hq _ (by simp)]; simp

theorem homogenize_one_zero (D : ℕ) (q : k[X]) : gram_form_eq_quadratic_of_sum D q (1 : k) 0 = q.coeff D := by
  rw [gram_form_basis_expansion, Finset.sum_eq_single D] <;> simp +contextual [Nat.sub_eq_zero_iff_le]
  exact fun _ _ _ => .inr (by omega)

theorem nat_degree_gram_form_le (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) :
    (gram_form_eq_quadratic_of_sum D q L L').natDegree ≤ D := by
  rw [gram_form_basis_expansion]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Polynomial.algebraMap_eq, mul_assoc]
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  exact (add_le_add (nat_degree_pow_le_of_linear hL i) (nat_degree_pow_le_of_linear hL' _)).trans
    (Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)).le

theorem homogenize_linear_substitution (D : ℕ) (q : k[X]) {L L' : k[X]} (hL : L.natDegree ≤ 1) (hL' : L'.natDegree ≤ 1) (x y : A) :
    gram_form_eq_quadratic_of_sum D (gram_form_eq_quadratic_of_sum D q L L') x y = gram_form_eq_quadratic_of_sum D q (gram_form_eq_quadratic_of_sum 1 L x y) (gram_form_eq_quadratic_of_sum 1 L' x y) := by
  rw [gram_form_basis_expansion D q L L', transpose_mul_block_diagonal, gram_form_basis_expansion]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := homogenize_mul_1 (nat_degree_pow_le_of_linear hL i) (nat_degree_pow_le_of_linear hL' (D - i)) x y
  rw [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.mp hi)] at hm
  rw [Polynomial.algebraMap_eq, mul_assoc, gram_form_constant_mul, hm, projective_image_polynomial_criterion hL, projective_image_polynomial_criterion hL', mul_assoc]

def base_bound_of_witness (s : OnePoint k) : k := s.elim 1 id
def filtered_coefficient_height_estimate (s : OnePoint k) : k := s.elim 0 fun _ => 1
def val (D : ℕ) (q : k[X]) (s : OnePoint k) : k := gram_form_eq_quadratic_of_sum D q (base_bound_of_witness s) (filtered_coefficient_height_estimate s)
def polynomial_expression_bound_map_of_monomials (s : OnePoint k) : k[X] := s.elim 1 fun v => X - C v

theorem nat_degree_le_pair_index (f g : k[X]) : f.natDegree ≤ polynomial_pair_index f g := le_max_left _ _

theorem nat_degree_right_le_pair_index (f g : k[X]) : g.natDegree ≤ polynomial_pair_index f g := le_max_right _ _

theorem value_at_infinity_eq_coeff (D : ℕ) (q : k[X]) : val D q OnePoint.infty = q.coeff D := homogenize_one_zero D q

theorem val_eq_hom {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (v : k) : val D q v = q.eval v := homogenize_eval_one hq v

theorem nat_degree_linear_factor_le_one (s : OnePoint k) : (polynomial_expression_bound_map_of_monomials s).natDegree ≤ 1 := by
  cases s with | infty => simp [polynomial_expression_bound_map_of_monomials] | coe v => exact natDegree_X_sub_C_le (r := v)

theorem rotated_pair_ne_zero (s : OnePoint k) : polynomial_expression_bound_map_of_monomials s ≠ 0 := by
  cases s with | infty => exact one_ne_zero | coe v => exact X_sub_C_ne_zero v

theorem linear_generator_vanishes (s : OnePoint k) : val 1 (polynomial_expression_bound_map_of_monomials s) s = 0 := by
  cases s with
  | infty => rw [value_at_infinity_eq_coeff]; simp [polynomial_expression_bound_map_of_monomials, coeff_one]
  | coe v => rw [val_eq_hom (nat_degree_linear_factor_le_one _)]; simp [polynomial_expression_bound_map_of_monomials]

theorem linear_eq_mul_generator_of_vanishing {L : k[X]} (hL : L.natDegree ≤ 1) {s : OnePoint k} (h : val 1 L s = 0) :
    ∃ c : k, L = C c * polynomial_expression_bound_map_of_monomials s := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, L = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hL⟩
  cases s with
  | infty =>
    exact ⟨b, by simp_all [value_at_infinity_eq_coeff, polynomial_expression_bound_map_of_monomials]⟩
  | coe v =>
    rw [val_eq_hom hL] at h; simp at h
    refine ⟨a, ?_⟩
    rw [show b = -(a * v) by linear_combination h]
    simp [polynomial_expression_bound_map_of_monomials]
    ring

theorem generator_coprime_of_nonvanishing {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) {s : OnePoint k} (h : val D q s ≠ 0) :
    IsCoprime (polynomial_expression_bound_map_of_monomials s) q := by
  cases s with
  | infty => exact isCoprime_one_left
  | coe v =>
    rw [val_eq_hom hq] at h
    exact (irreducible_X_sub_C v).coprime_iff_not_dvd.mpr fun hd => h (dvd_iff_isRoot.mp hd)

theorem projective_evaluation_eq_linear_form (l : OnePoint k) (f g : k[X]) : projective_polynomial_combination l f g = gram_form_eq_quadratic_of_sum 1 (polynomial_expression_bound_map_of_monomials l) g f := by
  cases l with
  | infty => show f = gram_form_eq_quadratic_of_sum 1 (1 : k[X]) g f; rw [gram_form_ones_eq_zero, pow_one]
  | coe v =>
    rw [show polynomial_expression_bound_map_of_monomials (v : OnePoint k) = C 1 * X + C (-v) by simp [polynomial_expression_bound_map_of_monomials, sub_eq_add_neg], homogenize_linear_eval]
    show g - C v * f = _; simp [Polynomial.algebraMap_eq]; ring

theorem rational_map_fixed_point (f g : k[X]) (s : OnePoint k) :
    rational_map_apply f g s = tangent_minor_cross_identity (val (polynomial_pair_index f g) f s) (val (polynomial_pair_index f g) g s) := by
  cases s with
  | infty => rw [value_at_infinity_eq_coeff, value_at_infinity_eq_coeff]; rfl
  | coe v => rw [val_eq_hom (nat_degree_le_pair_index f g), val_eq_hom (nat_degree_right_le_pair_index f g)]; rfl

theorem exists_projective_factorization_2 {b : OnePoint k} {D m : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    m ≤ finite_place_order b D q ↔ ∃ (E : ℕ) (r : k[X]), D = m + E ∧ r.natDegree ≤ E ∧ q = polynomial_expression_bound_map_of_monomials b ^ m * r := by
  cases b with
  | infty =>
    show m ≤ D - q.natDegree ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = 1 ^ m * r
    simp only [one_pow, one_mul]
    exact ⟨fun h => ⟨D - m, q, by omega, by omega, rfl⟩, by rintro ⟨E, r, rfl, hr, rfl⟩; omega⟩
  | coe v =>
    show m ≤ rootMultiplicity v q ↔ ∃ E r, D = m + E ∧ r.natDegree ≤ E ∧ q = (X - C v) ^ m * r
    rw [le_rootMultiplicity_iff h₀]
    constructor
    · rintro ⟨r, rfl⟩
      have hr0 : r ≠ 0 := by rintro rfl; simp at h₀
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero v)) hr0, natDegree_pow, natDegree_X_sub_C] at hq
      exact ⟨D - m, r, by omega, by omega, rfl⟩
    · rintro ⟨E, r, -, -, hr⟩; exact ⟨r, hr⟩

theorem finite_order_const_mul (b : OnePoint k) (D : ℕ) {c : k} (hc : c ≠ 0) (q : k[X]) :
    finite_place_order b D (C c * q) = finite_place_order b D q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  cases b with
  | infty => show D - (C c * q).natDegree = D - q.natDegree; rw [natDegree_C_mul hc]
  | coe v =>
    show rootMultiplicity v (C c * q) = rootMultiplicity v q
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hq), rootMultiplicity_C, zero_add]

private theorem not_both_top_coeff_zero {f g : k[X]} (h : IsCoprime f g)
    (e : max f.natDegree g.natDegree = f.natDegree) (hf : f.coeff (polynomial_pair_index f g) = 0)
    (hg : g.coeff (polynomial_pair_index f g) = 0) : False := by
  obtain rfl : f = 0 := leadingCoeff_eq_zero.mp (by rw [leadingCoeff, ← e]; exact hf)
  have hgd : g.natDegree = 0 := by simpa using e
  obtain rfl : g = 0 := by rw [eq_C_of_natDegree_eq_zero hgd]; simpa [polynomial_pair_index, hgd] using hg
  exact not_isUnit_zero (isCoprime_zero_left.mp h)

theorem polynomial_pair_not_both_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomial_pair_index f g) f s ≠ 0 ∨ val (polynomial_pair_index f g) g s ≠ 0 := by
  cases s with
  | infty =>
    rw [value_at_infinity_eq_coeff, value_at_infinity_eq_coeff]
    by_contra! hc
    rcases max_choice f.natDegree g.natDegree with e | e
    · exact not_both_top_coeff_zero h e hc.1 hc.2
    · have e' : polynomial_pair_index g f = polynomial_pair_index f g := max_comm _ _
      exact not_both_top_coeff_zero h.symm ((max_comm _ _).trans e) (e' ▸ hc.2) (e' ▸ hc.1)
  | coe v =>
    rw [val_eq_hom (nat_degree_le_pair_index f g), val_eq_hom (nat_degree_right_le_pair_index f g)]
    by_contra! hc
    exact not_isUnit_X_sub_C v (h.isUnit_of_dvd' (dvd_iff_isRoot.mpr hc.1) (dvd_iff_isRoot.mpr hc.2))

theorem pair_index_eq_of_nonzero_at_infty {D : ℕ} {f g : k[X]} (hf : f.natDegree ≤ D) (hg : g.natDegree ≤ D)
    (h : val D f OnePoint.infty ≠ 0 ∨ val D g OnePoint.infty ≠ 0) : polynomial_pair_index f g = D := by
  refine le_antisymm (max_le hf hg) ?_
  rcases h with h | h <;> rw [value_at_infinity_eq_coeff] at h <;> simp [polynomial_pair_index, le_natDegree_of_ne_zero h]

private theorem projective_ratio_zero (y : k) : tangent_minor_cross_identity 0 y = OnePoint.infty := by simp [tangent_minor_cross_identity]
private theorem projective_ratio_of_ne_zero {x : k} (hx : x ≠ 0) (y : k) : tangent_minor_cross_identity x y = ((y / x : k) : OnePoint k) := by
  simp [tangent_minor_cross_identity, hx]

theorem coordinate_mul_eval_eq_eval {c : k} (hc : c ≠ 0) (x y : k) : tangent_minor_cross_identity (c * x) (c * y) = tangent_minor_cross_identity x y := by
  by_cases hx : x = 0 <;> simp [tangent_minor_cross_identity, hx, hc, mul_div_mul_left]

theorem exists_projective_scalar {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ c : k, c ≠ 0 ∧ y = c * base_bound_of_witness (tangent_minor_cross_identity x y) ∧ x = c * filtered_coefficient_height_estimate (tangent_minor_cross_identity x y) := by
  by_cases hx : x = 0
  · subst hx
    rw [projective_ratio_zero]
    exact ⟨y, by simpa using h, (mul_one y).symm, (mul_zero y).symm⟩
  · rw [projective_ratio_of_ne_zero hx]; exact ⟨x, hx, (mul_div_cancel₀ y hx).symm, (mul_one x).symm⟩

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4
