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

private theorem projective_combination_infty (f g : k[X]) : projective_polynomial_combination OnePoint.infty f g = f := rfl
private theorem projective_polynomial_combination_coe (c : k) (f g : k[X]) : projective_polynomial_combination (c : OnePoint k) f g = g - C c * f := rfl

theorem projective_combination_mul (l : OnePoint k) (c x y : k[X]) : projective_polynomial_combination l (c * x) (c * y) = c * projective_polynomial_combination l x y := by
  induction l using OnePoint.rec <;> simp [projective_combination_infty, projective_polynomial_combination_coe]
  ring

theorem projective_combination_map (l : OnePoint k) (x y x' y' : k[X]) :
    projective_polynomial_combination l (x - x') (y - y') = projective_polynomial_combination l x y - projective_polynomial_combination l x' y' := by
  induction l using OnePoint.rec <;> simp [projective_combination_infty, projective_polynomial_combination_coe]
  ring

theorem nat_degree_projective_combination_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (projective_polynomial_combination l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [projective_combination_infty] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem nat_degree_linear_combination_le_1 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (projective_polynomial_combination_1 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [projective_polynomial_combination_1]

theorem derivation_cross_mul_of_cyclic (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = projective_polynomial_combination_1 l x y * projective_polynomial_combination l x' y' - projective_polynomial_combination l x y * projective_polynomial_combination_1 l x' y' := by
  induction l using OnePoint.rec <;> simp [projective_combination_infty, projective_polynomial_combination_coe, projective_polynomial_combination_1] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem analytic_eval_iff_filtered_section {n : ι → ℕ} : is_analytic_evaluation n N b l D x y ↔ FilteredRationalSection (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v wed_100 => (pullback_place_iff (nat_degree_projective_combination_le _ hx hy)).2 (h v wed_100)⟩,
    fun h => ⟨h.has_deriv_at_linear_exp_action, h.exists_gl_of_dyadic_inverse, fun v wed_100 => (pullback_place_iff (nat_degree_projective_combination_le _ h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse)).1 (h.exists_computable_phase_bound v wed_100)⟩⟩

theorem FilteredRationalSection.det_linear_evaluations_eq_det_mul_det (h : FilteredRationalSection m N b l D x y) (v : ι) : (projective_polynomial_combination (l v) x y).natDegree ≤ D :=
  nat_degree_projective_combination_le _ h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse

theorem FilteredRationalSection.mul {m' : ι → ℕ} (h : FilteredRationalSection m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, padic_matrix_polynomial_condition (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    FilteredRationalSection m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.has_deriv_at_linear_exp_action, natDegree_mul_le_of_le hc h.exists_gl_of_dyadic_inverse, fun v wed_100 => by
    rw [projective_combination_mul]
    exact (padic_matrix_polynomial_condition.mul hc (h.det_linear_evaluations_eq_det_mul_det v) (he v wed_100) (h.exists_computable_phase_bound v wed_100)).mono (hm v wed_100)⟩

theorem FilteredRationalSection.bound_const_mul (h : FilteredRationalSection m N b l D x y) (a : k) : FilteredRationalSection m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.has_deriv_at_linear_exp_action, (natDegree_C_mul_le _ _).trans h.exists_gl_of_dyadic_inverse, fun v wed_100 => by
    rw [projective_combination_mul]
    exact padic_matrix_polynomial_condition.bound_const_mul a (h.exists_computable_phase_bound v wed_100)⟩

theorem FilteredRationalSection.fg_adjoin_and_is_transcendence_basis (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D x' y') : FilteredRationalSection m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.has_deriv_at_linear_exp_action h'.has_deriv_at_linear_exp_action), (natDegree_sub_le _ _).trans (max_le h.exists_gl_of_dyadic_inverse h'.exists_gl_of_dyadic_inverse),
    fun v wed_100 => by rw [projective_combination_map]; exact padic_matrix_polynomial_condition.fg_adjoin_and_is_transcendence_basis (h.exists_computable_phase_bound v wed_100) (h'.exists_computable_phase_bound v wed_100)⟩

theorem FilteredRationalSection.exists_projective_factorization_of_minor (hb : Set.InjOn b N) (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = projective_factor_product m N b * r := by
  refine exists_projective_factorization m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.has_deriv_at_linear_exp_action h'.exists_gl_of_dyadic_inverse) (natDegree_mul_le_of_le h.exists_gl_of_dyadic_inverse h'.has_deriv_at_linear_exp_action))) fun v wed_100 => ?_
  rw [derivation_cross_mul_of_cyclic (l v) x y x' y']
  exact padic_matrix_polynomial_condition.fg_adjoin_and_is_transcendence_basis ((padic_matrix_polynomial_condition.mul (nat_degree_linear_combination_le_1 _ h.has_deriv_at_linear_exp_action h.exists_gl_of_dyadic_inverse) (h'.det_linear_evaluations_eq_det_mul_det v) (padic_condition_zero _ _ _) (h'.exists_computable_phase_bound v wed_100)).mono (by omega))
    ((padic_matrix_polynomial_condition.mul (h.det_linear_evaluations_eq_det_mul_det v) (nat_degree_linear_combination_le_1 _ h'.has_deriv_at_linear_exp_action h'.exists_gl_of_dyadic_inverse) (h.exists_computable_phase_bound v wed_100) (padic_condition_zero _ _ _)).mono (by omega))

theorem FilteredRationalSection.bound_of_disjoint_prime_supports (hb : Set.InjOn b N) (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.exists_projective_factorization_of_minor hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem FilteredRationalSection.scale_data_of_finite_set (h : FilteredRationalSection m N b l D x y) (wed_100 : padic_matrix_polynomial_condition (b v) D (m v + 1) (projective_polynomial_combination (l v) x y)) :
    FilteredRationalSection (m + Pi.single v 1) N b l D x y :=
  ⟨h.has_deriv_at_linear_exp_action, h.exists_gl_of_dyadic_inverse, fun w hw => by
    rcases eq_or_ne w v with rfl | eva_108
    · simpa using wed_100
    · simpa [eva_108] using h.exists_computable_phase_bound w hw⟩

theorem FilteredRationalSection.coeff_single_one_mul_1 (h : FilteredRationalSection m N b l D x y) (v : ι) :
    FilteredRationalSection (m + Pi.single v 1) N b l (1 + D) (polynomial_expression_bound_map_of_monomials (b v) * x) (polynomial_expression_bound_map_of_monomials (b v) * y) :=
  h.mul (linear_fraction_nat_degree_le_one _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | eva_108
    · simpa using prime_power_vanishing_at_point (b w) 1
    · simpa [eva_108] using padic_condition_zero (b w) 1 (polynomial_expression_bound_map_of_monomials (b v))) fun w _ => (add_comm (m w) _).le

theorem FilteredRationalSection.con_101 (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (wed_100 : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ FilteredRationalSection (m + Pi.single v 1) N b l E z w ∧
      FilteredRationalSection (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : polynomial_expression_bound_map_of_monomials (b v) ≠ 0 := (monic_linear_point_factor _).ne_zero
  by_cases hp : padic_matrix_polynomial_condition (b v) D (m v + 1) (projective_polynomial_combination (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.scale_data_of_finite_set hp, h'.coeff_single_one_mul_1 v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (nat_degree_point_factor_le (b v) e) (fun _ _ => padic_condition_zero _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ padic_matrix_polynomial_condition (b v) (e + D) (m v + 1) (projective_polynomial_combination (l v) (point_factor (b v) e * x) (point_factor (b v) e * y)) := by
    rwa [padic_matrix_polynomial_condition, projective_combination_mul, graded_column_choice_mul _ (nat_degree_point_factor_le _ _) (h.det_linear_evaluations_eq_det_mul_det v), point_factor_normalization, one_mul]
  obtain ⟨a, ha⟩ := padic_matrix_polynomial_condition.exists_scalar_sub_preserving_order (hu.exists_computable_phase_bound v wed_100) (h'.exists_computable_phase_bound v wed_100) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.coeff_single_one_mul_1 v, (h'.fg_adjoin_and_is_transcendence_basis (hu.bound_const_mul a)).scale_data_of_finite_set ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [projective_combination_map, projective_combination_mul]

end Step

theorem FilteredRationalSection.order (h : FilteredRationalSection m N b l D x y) (h' : FilteredRationalSection m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ FilteredRationalSection m N b l E z w ∧ FilteredRationalSection m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem geodesic_functional_estimate (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ FilteredRationalSection m N b l D x y ∧ FilteredRationalSection m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : FilteredRationalSection m N b l 0 x y :=
      ⟨hx, hy, fun v wed_100 => by rw [Finset.sum_eq_zero_iff.1 hs v wed_100]; exact padic_condition_zero _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, wed_100, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', wed_100, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', h_diff_64⟩ := h.con_101 h' hD hd wed_100
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' h_diff_64
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem exists_filtered_section_pair (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ FilteredRationalSection m N b l D x y ∧ FilteredRationalSection m N b l D' x' y' ∧
      x * y' - y * x' = projective_factor_product m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := geodesic_functional_estimate m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.exists_projective_factorization_of_minor hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.bound_const_mul (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + projective_factor_product m N b * hC⟩

end Ari_102.PrimeLocalAnalysis.FilteredRationalSections
