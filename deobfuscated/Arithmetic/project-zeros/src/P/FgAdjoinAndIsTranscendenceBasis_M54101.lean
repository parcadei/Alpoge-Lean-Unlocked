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
  rw [fg_adjoin_and_is_transcendence_basis, homogenize_linear_substitution _ _ natDegree_linear_le natDegree_linear_le, homogenize_linear_eval, homogenize_linear_eval]

theorem polynomial_action_comp (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : fg_adjoin_and_is_transcendence_basis γ' D (fg_adjoin_and_is_transcendence_basis γ D q) = fg_adjoin_and_is_transcendence_basis (γ * γ') D q := by
  rw [fg_adjoin_and_is_transcendence_basis, eval_binary_transform, fg_adjoin_and_is_transcendence_basis]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem polynomial_action_one {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis 1 D q = q := by
  simpa [fg_adjoin_and_is_transcendence_basis] using homogenize_x_one hq

theorem inverse_polynomial_transform {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis γ⁻¹ D (fg_adjoin_and_is_transcendence_basis γ D q) = q := by
  rw [polynomial_action_comp, mul_inv_cancel, polynomial_action_one hq]

theorem transcendence_bound_zero (D : ℕ) : fg_adjoin_and_is_transcendence_basis γ D 0 = 0 := by
  show gram_form_eq_quadratic_of_sum D 0 _ _ = 0
  simpa using gram_form_sub D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem polynomial_transform_eq_zero_iff {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : fg_adjoin_and_is_transcendence_basis γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← inverse_polynomial_transform γ hq, h, transcendence_bound_zero], fun h => h ▸ transcendence_bound_zero γ D⟩

theorem binary_transform_mul {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    fg_adjoin_and_is_transcendence_basis γ (D + E) (p * q) = fg_adjoin_and_is_transcendence_basis γ D p * fg_adjoin_and_is_transcendence_basis γ E q := homogenize_mul_1 hp hq _ _

theorem binary_transform_pow {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : fg_adjoin_and_is_transcendence_basis γ n (L ^ n) = fg_adjoin_and_is_transcendence_basis γ 1 L ^ n :=
  projective_image_polynomial_criterion hL n _ _

private theorem transcendence_weight_add (D : ℕ) (p q : k[X]) : fg_adjoin_and_is_transcendence_basis γ D (p + q) = fg_adjoin_and_is_transcendence_basis γ D p + fg_adjoin_and_is_transcendence_basis γ D q :=
  form_add_period _ _ _ _ _

theorem projective_combination_map (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    projective_polynomial_combination l (fg_adjoin_and_is_transcendence_basis γ D f) (fg_adjoin_and_is_transcendence_basis γ D g) = fg_adjoin_and_is_transcendence_basis γ D (projective_polynomial_combination l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [projective_polynomial_combination, fg_adjoin_and_is_transcendence_basis, gram_form_sub, gram_form_constant_mul, Polynomial.algebraMap_eq]

private theorem interpolation_bound_of_height : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem matrix_pair_ne_zero {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (interpolation_bound_of_height γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (interpolation_bound_of_height γ)

theorem projective_coordinates_not_both_zero (s : OnePoint k) : base_bound_of_witness s ≠ 0 ∨ filtered_coefficient_height_estimate s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [base_bound_of_witness, filtered_coefficient_height_estimate]

variable [DecidableEq k]

theorem linear_fraction_eval (s : OnePoint k) :
    γ • s = tangent_minor_cross_identity (γ 1 0 * base_bound_of_witness s + γ 1 1 * filtered_coefficient_height_estimate s) (γ 0 0 * base_bound_of_witness s + γ 0 1 * filtered_coefficient_height_estimate s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, tangent_minor_cross_identity, base_bound_of_witness, filtered_coefficient_height_estimate]
  | coe v => simp [OnePoint.smul_some_eq_ite, tangent_minor_cross_identity, base_bound_of_witness, filtered_coefficient_height_estimate]

theorem tangent_minor_transform {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • tangent_minor_cross_identity x y = tangent_minor_cross_identity (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := exists_projective_scalar h
  rw [linear_fraction_eval]
  refine (coordinate_mul_eval_eq_eval hc _ _).symm.trans (congrArg₂ tangent_minor_cross_identity ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem exists_projective_eval_factor (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (fg_adjoin_and_is_transcendence_basis γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := exists_projective_scalar (matrix_pair_ne_zero γ (projective_coordinates_not_both_zero s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [linear_fraction_eval]
  unfold val
  rw [eval_binary_transform, ← homogenize_smul_1, ← ha, ← hb]
  simp

theorem transform_linear_factor_eq_const_mul (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ fg_adjoin_and_is_transcendence_basis γ 1 (polynomial_expression_bound_map_of_monomials (γ • b)) = C c * polynomial_expression_bound_map_of_monomials b := by
  obtain ⟨c', -, hc'⟩ := exists_projective_eval_factor γ b
  obtain ⟨c, hc⟩ := linear_eq_mul_generator_of_vanishing (nat_degree_truncation_le γ 1 _) (by rw [hc', linear_generator_vanishes, mul_zero])
  refine ⟨c, fun h0 => rotated_pair_ne_zero (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, PolynomialMatrices_4.polynomial_transform_eq_zero_iff γ (nat_degree_linear_factor_le_one _)] at hc

theorem order_smul_le (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    finite_place_order (γ • b) D q ≤ finite_place_order b D (fg_adjoin_and_is_transcendence_basis γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (exists_projective_factorization_2 hq h₀).1 le_rfl
  generalize finite_place_order (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := transform_linear_factor_eq_const_mul γ b
  subst hD hqr
  refine (exists_projective_factorization_2 (nat_degree_truncation_le γ _ _) (mt (PolynomialMatrices_4.polynomial_transform_eq_zero_iff γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * fg_adjoin_and_is_transcendence_basis γ E r, rfl, (natDegree_C_mul_le _ _).trans (nat_degree_truncation_le γ E r), ?_⟩
  rw [binary_transform_mul γ (nat_degree_pow_le_of_linear (nat_degree_linear_factor_le_one _) m) hr, binary_transform_pow γ (nat_degree_linear_factor_le_one _),
    hc, mul_pow, ← C_pow]
  ring

theorem finite_order_polynomial_action (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    finite_place_order b D (fg_adjoin_and_is_transcendence_basis γ D q) = finite_place_order (γ • b) D q := by
  have := order_smul_le γ⁻¹ (γ • b) (nat_degree_truncation_le γ D q) (mt (PolynomialMatrices_4.polynomial_transform_eq_zero_iff γ hq).1 h₀)
  rw [inv_smul_smul, inverse_polynomial_transform γ hq] at this
  exact le_antisymm this (order_smul_le γ b hq h₀)

theorem transformed_pair_ne_zero {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (polynomial_pair_index f g) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) s ≠ 0 ∨ val (polynomial_pair_index f g) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) s ≠ 0 := by
  obtain ⟨c, hc, wed_100⟩ := exists_projective_eval_factor γ s
  simpa [wed_100, hc] using polynomial_pair_not_both_zero h (γ • s)

theorem pair_index_transform_1 {f g : k[X]} (h : IsCoprime f g) :
    polynomial_pair_index (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) = polynomial_pair_index f g :=
  pair_index_eq_of_nonzero_at_infty (nat_degree_truncation_le γ _ f) (nat_degree_truncation_le γ _ g) (transformed_pair_ne_zero γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem coprime_of_common_factor {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem coprime_after_subtraction {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := transform_linear_factor_eq_const_mul γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change fg_adjoin_and_is_transcendence_basis γ 1 1 = _ at hc
  have h1 := binary_transform_pow γ (L := 1) (by simp) (max a.natDegree b.natDegree + polynomial_pair_index f g)
  rw [one_pow, hc, ← hab, transcendence_weight_add, binary_transform_mul γ (le_max_left _ _) (nat_degree_le_pair_index f g),
    binary_transform_mul γ (le_max_right _ _) (nat_degree_right_le_pair_index f g)] at h1
  refine coprime_of_common_factor h1 ((transformed_pair_ne_zero γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro wed_100 <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (generator_coprime_of_nonvanishing (nat_degree_truncation_le γ _ _) wed_100)).pow_left

omit [DecidableEq k] in
theorem nat_degree_projective_combination_le_1 (l : OnePoint k) (f g : k[X]) : (projective_polynomial_combination l f g).natDegree ≤ polynomial_pair_index f g := by
  induction l using OnePoint.rec with
  | infty => exact nat_degree_le_pair_index f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (nat_degree_right_le_pair_index f g)
      ((natDegree_C_mul_le _ _).trans (nat_degree_le_pair_index f g)))

theorem source_action_preserves_local_order (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    submodule_le_of_prime_scale a b l (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) = submodule_le_of_prime_scale a (γ • b) l f g := by
  simp only [submodule_le_of_prime_scale, pair_index_transform_1 γ h, projective_combination_map, PolynomialMatrices_4.polynomial_transform_eq_zero_iff γ (nat_degree_projective_combination_le_1 l f g)]
  by_cases h0 : projective_polynomial_combination l f g = 0 <;> simp [h0, finite_order_polynomial_action γ b (nat_degree_projective_combination_le_1 l f g)]

theorem rational_map_precomposition {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    rational_map_apply (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) f) (fg_adjoin_and_is_transcendence_basis γ (polynomial_pair_index f g) g) s = rational_map_apply f g (γ • s) := by
  obtain ⟨c, hc, wed_100⟩ := exists_projective_eval_factor γ s
  rw [rational_map_fixed_point, rational_map_fixed_point, pair_index_transform_1 γ h, wed_100, wed_100, coordinate_mul_eval_eq_eval (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem regular_linear_combination (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, form_add_period, gram_form_constant_mul]

omit [DecidableEq k] in
theorem nat_degree_linear_combination_le (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ polynomial_pair_index f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (nat_degree_right_le_pair_index f g))
    ((natDegree_C_mul_le _ _).trans (nat_degree_le_pair_index f g)))

omit [DecidableEq k] in
theorem pair_index_linear_combination {f g : k[X]} (h : IsCoprime f g) :
    polynomial_pair_index (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = polynomial_pair_index f g :=
  pair_index_eq_of_nonzero_at_infty (nat_degree_linear_combination_le _ _ f g) (nat_degree_linear_combination_le _ _ f g) (by
    simpa only [regular_linear_combination] using (matrix_pair_ne_zero γ (polynomial_pair_not_both_zero h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem coprime_linear_fractional_pair {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (interpolation_bound_of_height γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem projective_combination_transform (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    projective_polynomial_combination (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * projective_polynomial_combination l f g := by
  obtain ⟨c, hc, h⟩ := transform_linear_factor_eq_const_mul γ l
  have := eval_binary_transform γ 1 (polynomial_expression_bound_map_of_monomials (γ • l)) g f
  rw [h, gram_form_constant_mul] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [projective_evaluation_eq_linear_form, projective_evaluation_eq_linear_form]; exact this.symm⟩

theorem target_action_preserves_local_order (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    submodule_le_of_prime_scale a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = submodule_le_of_prime_scale a b l f g := by
  obtain ⟨c, hc, hl⟩ := projective_combination_transform γ l f g
  simp [submodule_le_of_prime_scale, pair_index_linear_combination γ h, hl, finite_order_const_mul _ _ hc, hc]

theorem rational_map_postcomposition {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    rational_map_apply (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • rational_map_apply f g s := by
  rw [rational_map_fixed_point, rational_map_fixed_point, pair_index_linear_combination γ h, regular_linear_combination, regular_linear_combination, tangent_minor_transform γ (polynomial_pair_not_both_zero h s)]

end Ari_102.PrimeLocalAnalysis.PolynomialMatrices_4
