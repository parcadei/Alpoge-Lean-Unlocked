module

public import P.PolynomialExpressionBoundMapOfMonomial_M51580

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def fg_adjoin_and_is_transcendence_basis (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  gram_form_eq_quadratic_of_sum D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem nat_degree_truncation_le (D : ℕ) (q : k[X]) : (fg_adjoin_and_is_transcendence_basis γ D q).natDegree ≤ D :=
  nat_degree_gram_form_le D q natDegree_linear_le natDegree_linear_le

theorem eval_binary_transform (D : ℕ) (q : k[X]) (x y : A) : gram_form_eq_quadratic_of_sum D (fg_adjoin_and_is_transcendence_basis γ D q) x y =
    gram_form_eq_quadratic_of_sum D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [fg_adjoin_and_is_transcendence_basis, homogenize_linear_substitution D q natDegree_linear_le natDegree_linear_le, homogenize_linear_eval, homogenize_linear_eval]

theorem polynomial_action_comp (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : fg_adjoin_and_is_transcendence_basis γ' D (fg_adjoin_and_is_transcendence_basis γ D q) = fg_adjoin_and_is_transcendence_basis (γ * γ') D q := by
  rw [fg_adjoin_and_is_transcendence_basis, eval_binary_transform, fg_adjoin_and_is_transcendence_basis]
  congr 1 <;> simp only [algebraMap_eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem polynomial_action_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis 1 D q = q := by
  simpa [fg_adjoin_and_is_transcendence_basis] using homogenize_x_one hq

theorem inverse_polynomial_transform {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis γ⁻¹ D (fg_adjoin_and_is_transcendence_basis γ D q) = q := by
  rw [polynomial_action_comp, mul_inv_cancel, polynomial_action_one hq]

theorem transcendence_bound_zero (D : ℕ) : fg_adjoin_and_is_transcendence_basis γ D 0 = 0 := by
  simp [fg_adjoin_and_is_transcendence_basis, gram_form_eq_quadratic_of_sum]

theorem polynomial_transform_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← inverse_polynomial_transform γ hq, h, transcendence_bound_zero], fun h => h ▸ transcendence_bound_zero γ D⟩

theorem binary_transform_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    fg_adjoin_and_is_transcendence_basis γ (D + E) (p * q) = fg_adjoin_and_is_transcendence_basis γ D p * fg_adjoin_and_is_transcendence_basis γ E q := homogenize_mul_1 hp hq _ _

theorem binary_transform_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : fg_adjoin_and_is_transcendence_basis γ n (L ^ n) = fg_adjoin_and_is_transcendence_basis γ 1 L ^ n := projective_image_polynomial_criterion hL n _ _

theorem projective_combination_map (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    projective_polynomial_combination l (fg_adjoin_and_is_transcendence_basis γ D f) (fg_adjoin_and_is_transcendence_basis γ D g) = fg_adjoin_and_is_transcendence_basis γ D (projective_polynomial_combination l f g) := by
  cases l with
  | infty => rfl
  | coe v => simp only [projective_polynomial_combination, OnePoint.elim_some, fg_adjoin_and_is_transcendence_basis, gram_form_sub, gram_form_constant_mul, algebraMap_eq]

theorem matrix_pair_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra hc
  push Not at hc
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  rcases h with h | h
  · exact mul_ne_zero hd h (by linear_combination γ 1 1 * hc.1 - γ 0 1 * hc.2)
  · exact mul_ne_zero hd h (by linear_combination γ 0 0 * hc.2 - γ 1 0 * hc.1)

theorem projective_coordinates_not_both_zero (s : OnePoint k) : base_bound_of_witness s ≠ 0 ∨ filtered_coefficient_height_estimate s ≠ 0 := by
  cases s <;> simp [base_bound_of_witness, filtered_coefficient_height_estimate]

variable [DecidableEq k]

theorem linear_fraction_eval (s : OnePoint k) :
    γ • s = tangent_minor_cross_identity (γ 1 0 * base_bound_of_witness s + γ 1 1 * filtered_coefficient_height_estimate s) (γ 0 0 * base_bound_of_witness s + γ 0 1 * filtered_coefficient_height_estimate s) := by
  cases s with
  | infty => rw [OnePoint.smul_infty_eq_ite]; simp [tangent_minor_cross_identity, base_bound_of_witness, filtered_coefficient_height_estimate]
  | coe v => rw [OnePoint.smul_some_eq_ite]; simp [tangent_minor_cross_identity, base_bound_of_witness, filtered_coefficient_height_estimate]

theorem tangent_minor_transform {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • tangent_minor_cross_identity x y = tangent_minor_cross_identity (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_projective_scalar h
  rw [linear_fraction_eval, ← coordinate_mul_eval_eq_eval hc]
  congr 1
  · linear_combination -γ 1 0 * hy - γ 1 1 * hx
  · linear_combination -γ 0 0 * hy - γ 0 1 * hx

theorem exists_projective_eval_factor (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (fg_adjoin_and_is_transcendence_basis γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, hx, hy⟩ := exists_projective_scalar (matrix_pair_ne_zero γ (projective_coordinates_not_both_zero s)).symm
  rw [← linear_fraction_eval] at hx hy
  refine ⟨c, hc, fun D q => ?_⟩
  rw [val, eval_binary_transform, val, ← homogenize_smul_1, ← hx, ← hy]
  rfl

theorem transform_linear_factor_eq_const_mul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ fg_adjoin_and_is_transcendence_basis γ 1 (polynomial_expression_bound_map_of_monomials (γ • b)) = C c * polynomial_expression_bound_map_of_monomials b := by
  obtain ⟨c, -, hc⟩ := exists_projective_eval_factor γ b
  obtain ⟨e, he⟩ := linear_eq_mul_generator_of_vanishing (nat_degree_truncation_le γ 1 (polynomial_expression_bound_map_of_monomials (γ • b))) (by rw [hc, linear_generator_vanishes, mul_zero])
  refine ⟨e, ?_, he⟩
  rintro rfl
  rw [C_0, zero_mul, polynomial_transform_eq_zero_iff γ (nat_degree_linear_factor_le_one _)] at he
  exact rotated_pair_ne_zero _ he

theorem order_smul_le (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    finite_place_order (γ • b) D q ≤ finite_place_order b D (fg_adjoin_and_is_transcendence_basis γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (exists_projective_factorization_2 hq h₀).mp (le_refl (finite_place_order (γ • b) D q))
  obtain ⟨c, -, hc⟩ := transform_linear_factor_eq_const_mul γ b
  generalize finite_place_order (γ • b) D q = m at hD hqr
  rw [exists_projective_factorization_2 (nat_degree_truncation_le γ D q) ((polynomial_transform_eq_zero_iff γ hq).not.mpr h₀)]
  refine ⟨E, C (c ^ m) * fg_adjoin_and_is_transcendence_basis γ E r, hD, (natDegree_C_mul_le _ _).trans (nat_degree_truncation_le γ E r), ?_⟩
  rw [hqr, hD, binary_transform_mul γ (nat_degree_pow_le_of_linear (nat_degree_linear_factor_le_one _) m) hr, binary_transform_pow γ (nat_degree_linear_factor_le_one _), hc,
    C_pow]
  ring

theorem finite_order_polynomial_action (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    finite_place_order b D (fg_adjoin_and_is_transcendence_basis γ D q) = finite_place_order (γ • b) D q := by
  refine le_antisymm ?_ (order_smul_le γ b hq h₀)
  have h := order_smul_le γ⁻¹ (γ • b) (nat_degree_truncation_le γ D q) ((polynomial_transform_eq_zero_iff γ hq).not.mpr h₀)
  rwa [inv_smul_smul, inverse_polynomial_transform γ hq] at h

theorem transformed_pair_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomial_pair_index f g) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) s ≠ 0 ∨ val (polynomial_pair_index f g) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) s ≠ 0 := by
  obtain ⟨c, hc, com_102⟩ := exists_projective_eval_factor γ s
  rw [com_102, com_102]
  exact (polynomial_pair_not_both_zero h (γ • s)).imp (mul_ne_zero (pow_ne_zero _ hc)) (mul_ne_zero (pow_ne_zero _ hc))

theorem pair_index_transform_1 {f g : k[X]} (h : IsCoprime f g) :
    polynomial_pair_index (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) = polynomial_pair_index f g :=
  pair_index_eq_of_nonzero_at_infty (nat_degree_truncation_le _ _ _) (nat_degree_truncation_le _ _ _) (transformed_pair_ne_zero γ h _)

theorem coprime_after_subtraction {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) := by
  obtain ⟨u, v, huv⟩ := id h
  obtain ⟨c, hc, coefficient_linear_map_3⟩ := transform_linear_factor_eq_const_mul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at coefficient_linear_map_3
  set s : OnePoint k := γ⁻¹ • OnePoint.infty
  set n := polynomial_pair_index u v + polynomial_pair_index f g
  have exists_integer_of_power_basis_exists_root : fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index u v) u * fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f + fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index u v) v * fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g =
      (C c * polynomial_expression_bound_map_of_monomials s) ^ n := by
    rw [← binary_transform_mul γ (nat_degree_le_pair_index u v) (nat_degree_le_pair_index f g),
      ← binary_transform_mul γ (nat_degree_right_le_pair_index u v) (nat_degree_right_le_pair_index f g), ← coefficient_linear_map_3,
      ← binary_transform_pow γ (nat_degree_linear_factor_le_one _), fg_adjoin_and_is_transcendence_basis, fg_adjoin_and_is_transcendence_basis, ← form_add_period, huv]
    simp [fg_adjoin_and_is_transcendence_basis, polynomial_expression_bound_map_of_monomials, n]
  have eventually_distance_bound_of_rationality : ∀ q : k[X], val (polynomial_pair_index f g) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) q) s ≠ 0 →
      IsCoprime ((C c * polynomial_expression_bound_map_of_monomials s) ^ n) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) q) := fun q hq =>
    ((isCoprime_mul_unit_left_left (isUnit_C.mpr hc.isUnit) _ _).mpr
      (generator_coprime_of_nonvanishing (nat_degree_truncation_le _ _ _) hq)).pow_left
  refine IsRelPrime.isCoprime fun z hf hg => ?_
  have hz : z ∣ (C c * polynomial_expression_bound_map_of_monomials s) ^ n := exists_integer_of_power_basis_exists_root ▸ dvd_add (hf.mul_left _) (hg.mul_left _)
  rcases transformed_pair_ne_zero γ h s with hs | hs
  · exact (eventually_distance_bound_of_rationality f hs).isUnit_of_dvd' hz hf
  · exact (eventually_distance_bound_of_rationality g hs).isUnit_of_dvd' hz hg

omit [DecidableEq k] in
theorem nat_degree_projective_combination_le_1 (l : OnePoint k) (f g : k[X]) : (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g := by
  cases l with
  | infty => exact nat_degree_le_pair_index f g
  | coe v =>
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (nat_degree_right_le_pair_index f g) ((natDegree_C_mul_le _ _).trans (nat_degree_le_pair_index f g)))

theorem source_action_preserves_local_order (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    submodule_le_of_prime_scale a b l (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) = submodule_le_of_prime_scale a (γ • b) l f g := by
  rw [submodule_le_of_prime_scale, submodule_le_of_prime_scale, pair_index_transform_1 γ h, projective_combination_map]
  by_cases h₀ : projective_polynomial_combination l f g = 0
  · simp [transcendence_bound_zero, h₀]
  · simp [polynomial_transform_eq_zero_iff γ (nat_degree_projective_combination_le_1 l f g), h₀, finite_order_polynomial_action γ b (nat_degree_projective_combination_le_1 l f g) h₀]

theorem rational_map_precomposition {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    rational_map_apply (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) s = rational_map_apply f g (γ • s) := by
  obtain ⟨c, hc, com_102⟩ := exists_projective_eval_factor γ s
  rw [rational_map_fixed_point, rational_map_fixed_point, pair_index_transform_1 γ h, com_102, com_102, coordinate_mul_eval_eq_eval (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem regular_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp only [val, form_add_period, gram_form_constant_mul, Algebra.algebraMap_self_apply]

omit [DecidableEq k] in
theorem nat_degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ polynomial_pair_index f g :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans (nat_degree_right_le_pair_index f g))
    ((natDegree_C_mul_le _ _).trans (nat_degree_le_pair_index f g))

omit [DecidableEq k] in
theorem pair_index_linear_combination {f g : k[X]} (h : IsCoprime f g) :
    polynomial_pair_index (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = polynomial_pair_index f g := by
  refine pair_index_eq_of_nonzero_at_infty (nat_degree_linear_combination_le _ _ f g) (nat_degree_linear_combination_le _ _ f g) ?_
  rw [regular_linear_combination, regular_linear_combination]
  exact (matrix_pair_ne_zero γ (polynomial_pair_not_both_zero h _).symm).symm

omit [DecidableEq k] in
theorem coprime_linear_fractional_pair {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨u, v, huv⟩ := h
  have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using γ.det_ne_zero
  obtain ⟨e, he⟩ := hd.isUnit.exists_right_inv
  have lie_bracket_eq_zero_of_ne : (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) * C e = (1 : k[X]) := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, he, C_1]
  exact ⟨C e * (C (γ 0 0) * u - C (γ 0 1) * v), C e * (C (γ 1 1) * v - C (γ 1 0) * u),
    by linear_combination huv + (u * f + v * g) * lie_bracket_eq_zero_of_ne⟩

theorem projective_combination_transform (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    projective_polynomial_combination (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * projective_polynomial_combination l f g := by
  obtain ⟨c, hc, coefficient_linear_map_3⟩ := transform_linear_factor_eq_const_mul γ l
  refine ⟨c, hc, ?_⟩
  have h := eval_binary_transform γ 1 (polynomial_expression_bound_map_of_monomials (γ • l)) g f
  rw [coefficient_linear_map_3, gram_form_constant_mul, algebraMap_eq] at h
  rw [projective_evaluation_eq_linear_form, projective_evaluation_eq_linear_form, h]

theorem target_action_preserves_local_order (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    submodule_le_of_prime_scale a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = submodule_le_of_prime_scale a b l f g := by
  obtain ⟨c, hc, hl⟩ := projective_combination_transform γ l f g
  by_cases h₀ : projective_polynomial_combination l f g = 0 <;> simp [submodule_le_of_prime_scale, pair_index_linear_combination γ h, hl, finite_order_const_mul b _ hc, hc, h₀]

theorem rational_map_postcomposition {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    rational_map_apply (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • rational_map_apply f g s := by
  rw [rational_map_fixed_point, rational_map_fixed_point, pair_index_linear_combination γ h, regular_linear_combination, regular_linear_combination, tangent_minor_transform γ (polynomial_pair_not_both_zero h s)]

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4
