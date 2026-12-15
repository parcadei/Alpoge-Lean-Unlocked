module

public import P.PolynomialExpressionBoundMapOfMonomial_M80790

@[expose] public section

open Polynomial
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FilteredRationalSections

variable {k : Type} [Field k] {ι : Type}

structure FilteredRationalSection (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  has_deriv_at_linear_exp_action : x.natDegree ≤ D
  exists_gl_of_dyadic_inverse : y.natDegree ≤ D
  exists_computable_phase_bound : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) D (m v) (projective_polynomial_combination (l v) x y)

def projective_polynomial_combination_1 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem projective_combination_mul (l : OnePoint k) (c x y : k[X]) : projective_polynomial_combination l (c * x) (c * y) = c * projective_polynomial_combination l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem projective_combination_map (l : OnePoint k) (x y x' y' : k[X]) :
    projective_polynomial_combination l (x - x') (y - y') = projective_polynomial_combination l x y - projective_polynomial_combination l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem nat_degree_projective_combination_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (projective_polynomial_combination l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem nat_degree_linear_combination_le_1 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (projective_polynomial_combination_1 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem derivation_cross_mul_of_cyclic (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = projective_polynomial_combination_1 l x y * projective_polynomial_combination l x' y' - projective_polynomial_combination l x y * projective_polynomial_combination_1 l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem analytic_eval_iff_filtered_section {n : ι → ℕ} : is_analytic_evaluation n N b l D x y ↔ FilteredRationalSection (fun v => 2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v wed_100 => (pullback_place_iff (nat_degree_projective_combination_le _ h.1 h.2.1)).2 (h.2.2 v wed_100)⟩,
    fun h => ⟨h.has_deriv_at_linear_exp_action, h.exists_gl_of_dyadic_inverse, fun v wed_100 => (pullback_place_iff (nat_degree_projective_combination_le _ h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse)).1 (h.exists_computable_phase_bound v wed_100)⟩⟩

theorem FilteredRationalSection.det_linear_evaluations_eq_det_mul_det (h : FilteredRationalSection m N b l D x y) (v : ι) : (projective_polynomial_combination (l v) x y).natDegree ≤ D := nat_degree_projective_combination_le _ h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse

theorem FilteredRationalSection.mul {m' : ι → ℕ} (h : FilteredRationalSection m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    FilteredRationalSection m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.has_deriv_at_linear_exp_action), natDegree_mul_le.trans (add_le_add hc h.exists_gl_of_dyadic_inverse), fun v wed_100 => by
    rw [projective_combination_mul]
    exact (padic_matrix_polynomial_condition.mul hc (h.det_linear_evaluations_eq_det_mul_det v) (he v wed_100) (h.exists_computable_phase_bound v wed_100)).mono (hm v wed_100)⟩

theorem FilteredRationalSection.bound_const_mul (h : FilteredRationalSection m N b l D x y) (a : k) : FilteredRationalSection m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.has_deriv_at_linear_exp_action, (natDegree_C_mul_le _ _).trans h.exists_gl_of_dyadic_inverse, fun v wed_100 => by
    rw [projective_combination_mul]
    exact (h.exists_computable_phase_bound v wed_100).bound_const_mul a⟩

theorem FilteredRationalSection.fg_adjoin_and_is_transcendence_basis (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D x' y') : FilteredRationalSection m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.has_deriv_at_linear_exp_action h'.has_deriv_at_linear_exp_action), (natDegree_sub_le _ _).trans (max_le h.exists_gl_of_dyadic_inverse h'.exists_gl_of_dyadic_inverse),
    fun v wed_100 => by
      rw [projective_combination_map]
      exact (h.exists_computable_phase_bound v wed_100).fg_adjoin_and_is_transcendence_basis (h'.exists_computable_phase_bound v wed_100)⟩

theorem FilteredRationalSection.exists_projective_factorization_of_minor (hb : Set.InjOn b N) (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = projective_factor_product m N b * r := by
  refine exists_projective_factorization m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.has_deriv_at_linear_exp_action h'.exists_gl_of_dyadic_inverse)) (natDegree_mul_le.trans (add_le_add h.exists_gl_of_dyadic_inverse h'.has_deriv_at_linear_exp_action))))
    fun v wed_100 => ?_
  rw [derivation_cross_mul_of_cyclic (l v)]
  refine padic_matrix_polynomial_condition.fg_adjoin_and_is_transcendence_basis ?_ ?_
  · simpa using padic_matrix_polynomial_condition.mul (nat_degree_linear_combination_le_1 (l v) h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse) (h'.det_linear_evaluations_eq_det_mul_det v) (padic_condition_zero _ _ _) (h'.exists_computable_phase_bound v wed_100)
  · exact padic_matrix_polynomial_condition.mul (m' := 0) (h.det_linear_evaluations_eq_det_mul_det v) (nat_degree_linear_combination_le_1 (l v) h'.has_deriv_at_linear_exp_action h'.exists_gl_of_dyadic_inverse) (h.exists_computable_phase_bound v wed_100) (padic_condition_zero _ _ _)

theorem FilteredRationalSection.bound_of_disjoint_prime_supports (hb : Set.InjOn b N) (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.exists_projective_factorization_of_minor hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem FilteredRationalSection.scale_data_of_finite_set (h : FilteredRationalSection m N b l D x y) (wed_100 : padic_matrix_polynomial_condition (b v) D (m v + 1) (projective_polynomial_combination (l v) x y)) :
    FilteredRationalSection (m + Pi.single v 1) N b l D x y :=
  ⟨h.has_deriv_at_linear_exp_action, h.exists_gl_of_dyadic_inverse, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using wed_100
    · simpa [e] using h.exists_computable_phase_bound w hw⟩

theorem FilteredRationalSection.coeff_single_one_mul_1 (h : FilteredRationalSection m N b l D x y) (v : ι) :
    FilteredRationalSection (m + Pi.single v 1) N b l (1 + D) (polynomial_expression_bound_map_of_monomials (b v) * x) (polynomial_expression_bound_map_of_monomials (b v) * y) := by
  refine h.mul (linear_fraction_nat_degree_le_one (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using prime_power_vanishing_at_point (b w) 1
  · simpa [e] using padic_condition_zero _ _ _

theorem FilteredRationalSection.con_101 (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (wed_100 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ FilteredRationalSection (m + Pi.single v 1) N b l E z w ∧
      FilteredRationalSection (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : polynomial_expression_bound_map_of_monomials (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (monic_linear_point_factor _).ne_zero hd
  by_cases hx : padic_matrix_polynomial_condition (b v) D (m v + 1) (projective_polynomial_combination (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.scale_data_of_finite_set hx, h'.coeff_single_one_mul_1 v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : FilteredRationalSection m N b l (e + D) (point_factor (b v) e * x) (point_factor (b v) e * y) :=
      h.mul (nat_degree_point_factor_le _ _) (e := 0) (fun w _ => padic_condition_zero _ _ _) fun w _ => by simp
    have hu' : ¬ padic_matrix_polynomial_condition (b v) (e + D) (m v + 1) (projective_polynomial_combination (l v) (point_factor (b v) e * x) (point_factor (b v) e * y)) := by
      rwa [projective_combination_mul, padic_matrix_polynomial_condition, graded_column_choice_mul _ (nat_degree_point_factor_le _ _) (h.det_linear_evaluations_eq_det_mul_det v), point_factor_normalization, one_mul]
    obtain ⟨a, ha⟩ := (hu.exists_computable_phase_bound v wed_100).exists_scalar_sub_preserving_order (h'.exists_computable_phase_bound v wed_100) hu'
    rw [← projective_combination_mul, ← projective_combination_map] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.coeff_single_one_mul_1 v, (h'.fg_adjoin_and_is_transcendence_basis (hu.bound_const_mul a)).scale_data_of_finite_set ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem FilteredRationalSection.order (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ FilteredRationalSection m N b l E z w ∧ FilteredRationalSection m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem geodesic_functional_estimate (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ FilteredRationalSection m N b l D x y ∧ FilteredRationalSection m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v wed_100 => ?_⟩, ⟨by simp, by simp, fun v wed_100 => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v wed_100]
      exact padic_condition_zero _ _ _
  | succ s ih =>
    obtain ⟨v, wed_100, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', wed_100] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', g_of_lefschetz_and_symmetric_operators⟩ := h.con_101 h' hD hd wed_100
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' g_of_lefschetz_and_symmetric_operators
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem exists_filtered_section_pair (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ FilteredRationalSection m N b l D x y ∧ FilteredRationalSection m N b l D' x' y' ∧
      x * y' - y * x' = projective_factor_product m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := geodesic_functional_estimate m N b l
  obtain ⟨e, r, he, hr, dif_105⟩ := h.exists_projective_factorization_of_minor hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [dif_105, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.bound_const_mul _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = projective_factor_product m N b * C (c * c⁻¹) := by rw [dif_105, C_mul]; ring
    _ = projective_factor_product m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
