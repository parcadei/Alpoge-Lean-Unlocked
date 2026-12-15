import P.DistLeOfRareResidueError_M54013
import P.ExistsRightInverseMinorBound_M08591
set_option autoImplicit false

namespace AlgebraicCoordinates_1.C
open E291425 MvPolynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [Field Φ] [Algebra k Φ] {v O : Place_1 k Φ} {a b x y : Φ} {c d : k}

def IntegralMatrixHypotheses (v : Place_1 k Φ) (a : Φ) (c : k) : Prop := v.domain_vector_condition (a - algebraMap k Φ c) 1
theorem IntegralMatrixHypotheses.finrank_le_sum_local_contributions (h : IntegralMatrixHypotheses v a c) : v.domain_vector_condition a 0 := by simpa using (h.mono zero_le_one).add (v.constant_regular_at_place c)
theorem eval_rational_period_map (v : Place_1 k Φ) (c : k) : IntegralMatrixHypotheses v (algebraMap k Φ c) c := by simp [IntegralMatrixHypotheses]
theorem finite_place_approximation : IntegralMatrixHypotheses v a 0 ↔ v.domain_vector_condition a 1 := by simp [IntegralMatrixHypotheses]
theorem IntegralMatrixHypotheses.add (h : IntegralMatrixHypotheses v a c) (h' : IntegralMatrixHypotheses v b d) : IntegralMatrixHypotheses v (a + b) (c + d) := by
  simpa only [IntegralMatrixHypotheses, map_add, add_sub_add_comm] using Place_1.domain_vector_condition.add h h'
theorem IntegralMatrixHypotheses.fg_adjoin_and_is_transcendence_basis (h : IntegralMatrixHypotheses v a c) (h' : IntegralMatrixHypotheses v b d) : IntegralMatrixHypotheses v (a - b) (c - d) := by
  simpa only [IntegralMatrixHypotheses, map_sub, sub_sub_sub_comm a b] using Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis h h'
theorem IntegralMatrixHypotheses.mul (h : IntegralMatrixHypotheses v a c) (h' : IntegralMatrixHypotheses v b d) : IntegralMatrixHypotheses v (a * b) (c * d) := by
  have h1 := Place_1.domain_vector_condition.add (Place_1.domain_vector_condition.mul h h'.finrank_le_sum_local_contributions) ((v.constant_regular_at_place c).mul h')
  rwa [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at h1
theorem IntegralMatrixHypotheses.pow (h : IntegralMatrixHypotheses v a c) (n : ℕ) : IntegralMatrixHypotheses v (a ^ n) (c ^ n) := by
  induction n with
  | zero => simp [IntegralMatrixHypotheses]
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h
theorem IntegralMatrixHypotheses.eq (h : IntegralMatrixHypotheses v a c) (h' : IntegralMatrixHypotheses v a d) : c = d := by
  have h1 := Place_1.domain_vector_condition.fg_adjoin_and_is_transcendence_basis h' h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.constant_domain_iff_zero, sub_eq_zero] at h1
theorem IntegralMatrixHypotheses.exists_adjoin_coeffs_of_valuation_cover (h : IntegralMatrixHypotheses v a c) (c0 : c ≠ 0) : a ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le a = 0 := by
  have h1 : ¬ v.domain_vector_condition a 1 := fun e => c0 (h.eq (finite_place_approximation.2 e))
  have h2 := (domain_iff_le_exponent v le_rfl).1 h.finrank_le_sum_local_contributions
  rw [v.order_condition_iff_div_uniformizer, not_or] at h1
  exact ⟨h1.1, by omega⟩
theorem valuation_exponent_add_eq_left (a0 : a ≠ 0) (h : v.domain_vector_condition b (v.valuation_pow_degree_le_of_total_degree_le a + 1)) : a + b ≠ 0 ∧ v.valuation_pow_degree_le_of_total_degree_le (a + b) = v.valuation_pow_degree_le_of_total_degree_le a := by
  have h1 : ¬ v.domain_vector_condition (a + b) (v.valuation_pow_degree_le_of_total_degree_le a + 1) := fun e => by simpa [v.domain_condition_iff_valuation_le a0] using e.fg_adjoin_and_is_transcendence_basis h
  have h2 := (v.valuation_exponent_spec_1 a).add (h.mono (by omega))
  rw [v.order_condition_iff_div_uniformizer, not_or] at h1
  rw [v.domain_condition_iff_valuation_le h1.1] at h2
  exact ⟨h1.1, by omega⟩
theorem symplectic_phase_eq {ι : Type} {y : ι → Φ} {p : ι → k} {n : ℤ} (hn : 0 ≤ n) (h : ∀ i, v.domain_vector_condition (y i - algebraMap k Φ (p i)) n)
    (A : MvPolynomial ι k) : v.domain_vector_condition (aeval y A - algebraMap k Φ (eval p A)) n := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simpa only [map_add, add_sub_add_comm] using hs.add ht
  | mul_X s i hs =>
    have h1 := hs.mul (((h i).mono hn).add (v.constant_regular_at_place (p i)))
    have h2 := (v.constant_regular_at_place (eval p s)).mul (h i)
    rw [add_zero, sub_add_cancel] at h1
    rw [zero_add] at h2
    simpa only [map_mul, aeval_X, eval_X, sub_mul, mul_sub, sub_add_sub_cancel] using h1.add h2
theorem transcendence_basis_place_bound {ι : Type} [Fintype ι] [DecidableEq ι] (D : Derivation k Φ Φ) (y : ι → Φ) (A : MvPolynomial ι k) :
    D (aeval y A) = ∑ i, aeval y (pderiv i A) * D (y i) := by
  induction A using MvPolynomial.induction_on with
  | C a => simp
  | add s t hs ht => simp [hs, ht, add_mul, Finset.sum_add_distrib]
  | mul_X s i hs =>
    simp [hs, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, apply_ite (aeval y), mul_assoc]

variable [IsAlgClosed k] [CharZero k] [IsCurveFunctionField k Φ]
theorem exists_place_not_mem_finset (S : Finset (Place_1 k Φ)) : ∃ v, v ∉ S := by
  classical
  obtain ⟨t, ht, -⟩ := IsCurveFunctionField.out (k := k) (Φ := Φ)
  choose! r hr using fun (v : Place_1 k Φ) (wed_100 : v.domain_vector_condition t 0) => v.valuation_specialization_of_injective wed_100
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (S.image r)
  obtain ⟨T, t1, t2⟩ := exists_finset_covering_complex_roots (k := k) (t - algebraMap k Φ c)
  obtain ⟨v, wed_100, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by rw [IntegralSubfield.total_degree_aeval_le_of_affine_1]; exact_mod_cast (flag_rank_pos ht).ne'))
  have e : IntegralMatrixHypotheses v t c := v.order_condition_iff_div_uniformizer.2 (.inr ((t1 v).1 wed_100))
  exact ⟨v, fun n => hc (Finset.mem_image.2 ⟨v, n, IntegralMatrixHypotheses.eq (hr v e.finrank_le_sum_local_contributions) e⟩)⟩

theorem neg_quadratic_le_eliminant (P : WittCoordinateLift k 2) : -(2 * (P.e : ℤ) ^ 2 + 1) ≤ exists_bounded_eliminant_of_invariant_family k P.Φ := by
  classical
  obtain ⟨i, hi⟩ := P.exists_transcendental_coordinate
  have ib : P.b ≠ i := fun e => hi (by rw [← e, P.one]; exact isAlgebraic_one)
  obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := (by decide : ∀ b i : Fin 3, b ≠ i → ∃ j, b ∉ ({i, j} : Finset (Fin 3)) ∧ i ≠ j ∧
    Finset.univ = ({b, i, j} : Finset (Fin 3))) _ _ ib
  have al : ∀ l, l = P.b ∨ l = i ∨ l = j := fun l => by simpa using tensor_valuation_bound.subset (Finset.mem_univ l)
  obtain ⟨D, d0, d1⟩ := IntegralSubfield.exists_basic_open_in_neighborhood hi
  have H0 := (P.laurent_aeval_eq_zero_iff P.singular_etale_chart_holds.2).2 dvd_rfl
  have hg := fun l => P.singular_etale_chart_holds.2.pderiv (i := l)
  have r1 := transcendence_basis_place_bound D P.y P.H
  have r2 := congrArg (aeval P.y) P.singular_etale_chart_holds.2.sum_X_mul_pderiv
  rw [H0, map_zero, tensor_valuation_bound, Finset.sum_insert derivation_coordinate_eq_sum, Finset.sum_pair deriv_eq_sub_base_value, P.one, d1, D.map_one_eq_zero, mul_zero, zero_add,
    mul_one, eq_comm, add_eq_zero_iff_neg_eq] at r1
  have symmetric_shear_conjugation : aeval P.y (pderiv j P.H) ≠ 0 := fun e => by
    obtain ⟨l, hl⟩ := not_dvd_partial_derivative P.prime_height P.prime_height.squarefree dvd_rfl
    rw [e, zero_mul, neg_eq_zero] at r1
    rw [tensor_valuation_bound, Finset.sum_insert derivation_coordinate_eq_sum, Finset.sum_pair deriv_eq_sub_base_value] at r2
    refine hl ((P.laurent_aeval_eq_zero_iff (hg l)).1 ?_)
    rcases al l with rfl | rfl | rfl
    exacts [by simpa [H0, e, r1, P.one] using r2, r1, e]
  obtain ⟨μ, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply⟩ : ∃ μ : Place_1 k P.Φ → ℤ, (∀ v : Place_1 k P.Φ, v.padic_matrix_polynomial_condition P.y (pderiv j P.H) (μ v)) ∧
      (∀ v, 0 ≤ μ v) ∧ ∀ v : Place_1 k P.Φ, v.domain_vector_condition (D (P.y j)) (-μ v) :=
    ⟨fun v => v.valuation_pow_degree_le_of_total_degree_le (aeval P.y (pderiv j P.H)) - (P.H.totalDegree - 1 : ℕ) * v.valuation_pair_one_supported P.y,
      fun v => (Place_1.pullback_place_iff (hg j)).2 ((v.valuation_exponent_spec_1 _).mono (by linarith)),
      fun v => by linarith [(v.domain_condition_iff_valuation_le symmetric_shear_conjugation).1 ((Place_1.pullback_place_iff (hg j)).1 (v.eq_zero_of_valuation_independence _ _))],
      fun v => ((Place_1.domain_mul_iff symmetric_shear_conjugation).1 (r1 ▸ ((Place_1.pullback_place_iff (hg i)).1 (v.eq_zero_of_valuation_independence _ _)).exi_106)).mono (by linarith)⟩
  have exists_continuous_polynomial_divided_difference : ∀ (v : Place_1 k P.Φ) l (c : k), v.domain_vector_condition (D (P.y l)) (-μ v) → v.valuation_pow_degree_le_of_total_degree_le (P.y l - algebraMap k _ c) ≠ 0 →
      1 - v.valuation_pow_degree_le_of_total_degree_le (P.y l - algebraMap k _ c) - μ v ≤ v.exists_derivation_prescribed_orders D := fun v l c a b => by
    obtain ⟨s, t⟩ := v.pole_order_interpolation_bound d0 b
    rw [map_sub, D.map_algebraMap, sub_zero] at s t
    rw [v.domain_condition_iff_valuation_le s] at a
    omega
  have number_field_polynomial_data_2 : ∀ v : Place_1 k P.Φ, v.domain_vector_condition (D (P.y i)) (-μ v) := fun v => d1 ▸ v.order_one_iff_nonunit.mono (neg_nonpos.2 (dot_product_singleton_words v))
  have nu : ∀ v : Place_1 k P.Φ, ∃ n : ℤ, 1 - n - μ v ≤ v.exists_derivation_prescribed_orders D ∧
      ∀ (A : GeneratedDegreeBound k 2) r, A.IsHomogeneous r → v.padic_matrix_polynomial_condition P.y A 1 → v.padic_matrix_polynomial_condition P.y A n := fun v => by
    by_cases e : ∀ l, v.domain_vector_condition (P.y l) 0
    · choose p hp using fun l => v.valuation_specialization_of_injective (e l)
      have z : v.valuation_pair_one_supported P.y = 0 := Place_1.valuation_eq_of_exact_order (i := P.b) e (by simp [P.one, Place_1.order_condition_iff_div_uniformizer])
      have frame_residual : (fun l => P.y l - algebraMap k _ (p l)) ≠ 0 := fun s =>
        transcendental_alg_equiv_iff.1 hi _ (sub_eq_zero.1 (congrFun s i))
      obtain ⟨l, analytic_at_of_local_condition, l1⟩ := v.exists_coordinate_attaining_valuation_1 frame_residual
      have exists_square_decomposition_of_quartic := (v.domain_condition_iff_valuation_le analytic_at_of_local_condition).1 (hp l)
      refine ⟨_, exists_continuous_polynomial_divided_difference v l (p l) ?_ (by omega), fun A r hA s => ?_⟩
      · rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.local_rank_bound_of_over _, number_field_polynomial_data_2 v, ad_cube_apply_eq_ad_apply v]
      rw [Place_1.pullback_place_iff hA, z, mul_zero, zero_add] at s ⊢
      have := symplectic_phase_eq (by omega) (fun s => l1 ▸ v.domain_vector_at_coordinate (fun l => P.y l - algebraMap k _ (p l)) s) A
      rwa [IntegralMatrixHypotheses.eq (symplectic_phase_eq zero_le_one hp A) (finite_place_approximation.2 s), map_zero, sub_zero] at this
    · obtain ⟨l, hl⟩ := not_forall.1 e
      have := exists_continuous_polynomial_divided_difference v l 0 (by
        rcases al l with rfl | rfl | rfl
        exacts [by rw [P.one, D.map_one_eq_zero]; exact v.local_rank_bound_of_over _, number_field_polynomial_data_2 v, ad_cube_apply_eq_ad_apply v])
      rw [domain_iff_le_exponent v le_rfl] at hl
      rw [map_zero, sub_zero] at this
      exact ⟨1, by have := this (by omega); omega, fun _ _ _ => id⟩
  choose ν n1 power_growth_estimate_of_le_pow using nu
  rw [eliminant_eq_of_fundamental_bounds d0, finsum_eq_sum_of_support_subset _ (s := (finite_derivation_support D).toFinset) fun v wed_100 => by simpa using wed_100]
  generalize (finite_derivation_support D).toFinset = S
  obtain ⟨O, hO⟩ := exists_place_not_mem_finset S
  have e0 := P.ramification_index_pos
  obtain ⟨N, hN⟩ : ∃ N, N + S.card + 1 = P.e * (S.card + 1) := ⟨P.e * (S.card + 1) - (S.card + 1), by
    have := Nat.le_mul_of_pos_left (S.card + 1) e0; omega⟩
  have ne : ∀ v ∈ S, v ≠ O := fun v wed_100 => ne_of_mem_of_not_mem wed_100 hO
  obtain ⟨A, a1, a2, a3⟩ := exists_computable_phase_bound P (S.card + 1) (insert O S) (fun v => if v = O then N else 1) (by
    rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v wed_100 => if_neg (ne v wed_100), ← Finset.card_eq_sum_ones]
    omega)
  have h1 := sum_orders_le_degree_mul_height a1 a2 (insert O S) (fun v => if v = O then N else ν v) fun v wed_100 => by
    have := a3 v wed_100
    split_ifs at this ⊢
    exacts [this, power_growth_estimate_of_le_pow v A _ a1 this]
  have h2 := sum_orders_le_degree_mul_height (hg j) symmetric_shear_conjugation S μ fun v _ => m1 v
  have h3 := Finset.sum_le_sum (s := S) fun v _ => n1 v
  have h4 : ((P.H.totalDegree - 1 : ℕ) : ℤ) ≤ P.e := Nat.cast_le.2 (Nat.sub_le _ _)
  rw [Finset.sum_insert hO, if_pos rfl, Finset.sum_congr rfl fun v wed_100 => if_neg (ne v wed_100), ← P.eval_fderiv_eq_sum] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_one] at h3
  rw [← P.eval_fderiv_eq_sum] at h2
  zify at hN
  push_cast at h1
  nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg P.e)]

theorem exists_weierstrass_equation (hx : MinimalPole O x) (h2 : O.valuation_pow_degree_le_of_total_degree_le x = -2) (hy : EquivariantDomainMap O y) (h3 : O.valuation_pow_degree_le_of_total_degree_le y = -3) : ∃ (y : Φ) (p q r : k), EquivariantDomainMap O y ∧
    O.valuation_pow_degree_le_of_total_degree_le y = -3 ∧ y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r := by
  have x0 : x ≠ 0 := fun e => by simp [e] at h2
  have frame_residual : y ≠ 0 := fun e => by simp [e] at h3
  obtain ⟨valuation_extension_of_approximation, eval_zero_combination_eq_sq⟩ := dist_le_of_rare_residue_error (O := O) (a := x ^ 3) (pow_ne_zero 2 frame_residual) ((O.valuation_exponent_spec_1 _).mono (by simp [h2, h3]))
  have c0 : valuation_extension_of_approximation ≠ 0 := fun e => by simp [e, O.domain_condition_iff_valuation_le (pow_ne_zero 3 x0), h2, h3] at eval_zero_combination_eq_sq
  obtain ⟨curve_point_bound_of_auxiliary_bounds, integral_polynomial_hypothesis_of_aux_conditions⟩ := dist_le_of_rare_residue_error (mul_ne_zero x0 frame_residual) (eval_zero_combination_eq_sq.mono (by simp [O.valuation_exponent_mul x0 frame_residual, h2, h3]))
  obtain ⟨integer_ring_criterion_of_saturation, finite_prime_condition_of_max_valuation_diff⟩ := dist_le_of_rare_residue_error (pow_ne_zero 2 x0) (integral_polynomial_hypothesis_of_aux_conditions.mono (by simp [O.valuation_exponent_mul x0 frame_residual, h2, h3]))
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, spe_100⟩ := dist_le_of_rare_residue_error frame_residual (finite_prime_condition_of_max_valuation_diff.mono (by simp [h2, h3]))
  obtain ⟨α, β, e⟩ := hx.polynomial_expression_bound_map_of_monomials (fun v wed_100 => ((((hx.reg.pow 3 v wed_100).fg_adjoin_and_is_transcendence_basis ((hy.pow 2 v wed_100).smul valuation_extension_of_approximation)).fg_adjoin_and_is_transcendence_basis
    ((hx.reg.mul hy v wed_100).smul curve_point_bound_of_auxiliary_bounds)).fg_adjoin_and_is_transcendence_basis ((hx.reg.pow 2 v wed_100).smul integer_ring_criterion_of_saturation)).fg_adjoin_and_is_transcendence_basis ((hy v wed_100).smul curve_point_vanishing_of_fiber_hypotheses))
    ((domain_iff_le_exponent O hx.neg.le).1 (spe_100.mono (by omega)))
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq valuation_extension_of_approximation two_pos
  have s0 : s ≠ 0 := fun e => c0 (by simp [e])
  obtain ⟨curve_point_bound_of_auxiliary_bounds, rfl⟩ : ∃ t, curve_point_bound_of_auxiliary_bounds = 2 * s * t := ⟨curve_point_bound_of_auxiliary_bounds / (2 * s), by field_simp⟩
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, rfl⟩ : ∃ t, curve_point_vanishing_of_fiber_hypotheses = 2 * s * t := ⟨curve_point_vanishing_of_fiber_hypotheses / (2 * s), by field_simp⟩
  have s1 : O.valuation_pow_degree_le_of_total_degree_le (s • y) = -3 := by rw [Algebra.smul_def, O.valuation_exponent_mul ((map_ne_zero _).2 s0) frame_residual, O.order_constant_eq_zero, h3, zero_add]
  refine ⟨s • y + (curve_point_bound_of_auxiliary_bounds • x + algebraMap k Φ curve_point_vanishing_of_fiber_hypotheses), curve_point_bound_of_auxiliary_bounds ^ 2 - integer_ring_criterion_of_saturation, 2 * curve_point_bound_of_auxiliary_bounds * curve_point_vanishing_of_fiber_hypotheses - α, curve_point_vanishing_of_fiber_hypotheses ^ 2 - β,
    fun v wed_100 => ((hy v wed_100).smul s).add (hx.reg.vanishing_of_homogeneous_saturation _ _ v wed_100), (valuation_exponent_add_eq_left (smul_ne_zero s0 frame_residual)
      ((((O.valuation_exponent_spec_1 x).mono (by omega)).smul curve_point_bound_of_auxiliary_bounds).add ((O.constant_regular_at_place curve_point_vanishing_of_fiber_hypotheses).mono (by omega)))).2.trans s1, ?_⟩
  simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_ofNat] at e ⊢
  linear_combination -e

variable [Field E] [Algebra k E] [IsCurveFunctionField k E]
theorem minimal_pole_restriction_comparison (φ : E →ₐ[k] Φ) {P Q : Place_1 k Φ} {h : Φ} {z : E} (hh : MinimalPole P h) (hz : MinimalPole (exists_residue_specialization φ P) z)
    (le : (exists_residue_specialization φ P).valuation_pow_degree_le_of_total_degree_le z ≤ P.valuation_pow_degree_le_of_total_degree_le h) (e : exists_residue_specialization φ O = exists_residue_specialization φ P) (h1 : O.domain_vector_condition h 1) (h2 : Q.domain_vector_condition h 1) : exists_residue_specialization φ Q = exists_residue_specialization φ P := by
  obtain ⟨m, α, β, m0, -, -, rel, -, eventually_distance_bound_of_rationality⟩ := (con_101 φ hh hz).2 le
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  have ev : ∀ (v : Place_1 k Φ) (γ : ℕ → k), v.domain_vector_condition h 1 →
      IntegralMatrixHypotheses v (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (γ i) * h ^ i) (γ 0) := fun v γ s => by
    rw [IntegralMatrixHypotheses, Finset.sum_range_succ', pow_zero, mul_one, add_sub_cancel_right]
    exact Place_1.domain_vector_condition.pol_100 fun i _ => ((v.constant_regular_at_place _).mul (s.pow _)).mono (by omega)
  have r : (∑ i ∈ Finset.range (m + 1), algebraMap k Φ (α i) * h ^ i) * φ z =
      0 - (h ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap k Φ (β i) * h ^ i) := by
    rw [← rel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring
  have eval_sum_eq_zero_map := fun (v : Place_1 k Φ) (s : v.domain_vector_condition h 1) =>
    r ▸ (finite_place_approximation.2 (v.local_rank_bound_of_over 1)).fg_adjoin_and_is_transcendence_basis (((finite_place_approximation.2 s).pow (m + 1)).add (ev v β s))
  have a0 : α 0 = 0 := by_contra fun n => by
    have s := Place_1.domain_vector_condition.cancel_nonzero_differentiable_factor (m := 0) (n := 0) (eval_sum_eq_zero_map O h1).finrank_le_sum_local_contributions fun t => n ((ev O α h1).eq (finite_place_approximation.2 t))
    rw [domain_condition_specialization_iff, e, domain_iff_le_exponent _ le_rfl] at s
    exact s.not_gt hz.neg
  by_contra n
  have s := (eval_sum_eq_zero_map Q h2).eq (finite_place_approximation.2 ((finite_place_approximation.1 (a0 ▸ ev Q α h2)).mul ((domain_condition_specialization_iff φ Q z).2 (hz.reg _ n))))
  exact eventually_distance_bound_of_rationality 0 (by simpa [Finset.sum_range_succ'] using s) (by simp [Finset.sum_range_succ', a0])

theorem exists_auxiliary_constant (galois_valuation_estimate : ∀ (O : Place_1 k Φ) a, EquivariantDomainMap O a → O.valuation_pow_degree_le_of_total_degree_le a ≠ -1) (hx : MinimalPole O x) (h2 : O.valuation_pow_degree_le_of_total_degree_le x = -2) (hy : EquivariantDomainMap O y)
    (h3 : O.valuation_pow_degree_le_of_total_degree_le y = -3) {p q r a : k}
    (e : y ^ 2 = x ^ 3 + algebraMap k Φ p * x ^ 2 + algebraMap k Φ q * x + algebraMap k Φ r) {P : Place_1 k Φ}
    (ha : IntegralMatrixHypotheses P x a) (c0 : a ^ 3 + p * a ^ 2 + q * a + r ≠ 0) : ∃ (h : Φ) (Q : Place_1 k Φ) (a' : k), MinimalPole P h ∧
      P.valuation_pow_degree_le_of_total_degree_le h = -2 ∧ O.domain_vector_condition h 1 ∧ Q.domain_vector_condition h 1 ∧ IntegralMatrixHypotheses Q x a' ∧
        4 * (a ^ 3 + p * a ^ 2 + q * a + r) * (a' + p + 2 * a) = (3 * a ^ 2 + 2 * p * a + q) ^ 2 := by
  classical
  have frame_residual : y ≠ 0 := fun e => by simp [e] at h3
  have h_ne_99 : P ≠ O := fun s => ((domain_iff_le_exponent O le_rfl).1 (s ▸ ha.finrank_le_sum_local_contributions)).not_gt hx.neg
  obtain ⟨b, hb : IntegralMatrixHypotheses P y b⟩ := P.valuation_specialization_of_injective (hy P h_ne_99)
  have evr_100 := (hb.pow 2).eq (e ▸ (((ha.pow 3).add ((eval_rational_period_map P p).mul (ha.pow 2))).add ((eval_rational_period_map P q).mul ha)).add (eval_rational_period_map P r))
  have exi_122 : b ≠ 0 := fun s => c0 (by rw [← evr_100, s, zero_pow two_ne_zero])
  obtain ⟨l, hl⟩ : ∃ l, 2 * b * l = 3 * a ^ 2 + 2 * p * a + q := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero exi_122)⟩
  have vector_submodule_of_matrix := congrArg (algebraMap k Φ) evr_100
  have differential_field_condition_11 := congrArg (algebraMap k Φ) hl
  simp only [map_add, map_mul, map_pow, map_ofNat] at vector_submodule_of_matrix differential_field_condition_11
  obtain ⟨exists_minor_with_bounded_coordinates_1, log_product_ratio_le_matrix_bound, first_variable_not_mem_ideal⟩ := hx.fg_adjoin_and_is_transcendence_basis a
  obtain ⟨t, ht⟩ : ∃ t, t = algebraMap k Φ b + algebraMap k Φ l * (x - algebraMap k Φ a) := ⟨_, rfl⟩
  have t1 : EquivariantDomainMap O t := fun v wed_100 => ht ▸ (v.constant_regular_at_place b).add ((v.constant_regular_at_place l).mul (exists_minor_with_bounded_coordinates_1.reg v wed_100))
  have t2 : O.domain_vector_condition t (O.valuation_pow_degree_le_of_total_degree_le y + 1) :=
    ht ▸ ((O.constant_regular_at_place b).mono (by omega)).add (((O.constant_regular_at_place l).mul (O.valuation_exponent_spec_1 _)).mono (by omega))
  have matrix_submodule_bound_combined : ∀ v, IntegralMatrixHypotheses v x a → IntegralMatrixHypotheses v t b := fun v s => by
    simpa [ht] using (eval_rational_period_map v b).add ((eval_rational_period_map v l).mul (s.fg_adjoin_and_is_transcendence_basis (eval_rational_period_map v a)))
  have id : (y - t) * ((y + t) / (x - algebraMap k Φ a) ^ 2) = x - algebraMap k Φ (l ^ 2 - p - 2 * a) := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 first_variable_not_mem_ideal), ht]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    linear_combination e - vector_submodule_of_matrix - (x - algebraMap k Φ a) * differential_field_condition_11
  obtain ⟨u0, u1⟩ := valuation_exponent_add_eq_left frame_residual t2
  obtain ⟨wei_121, tez_100⟩ := valuation_exponent_add_eq_left frame_residual t2.exi_106
  rw [← sub_eq_add_neg] at wei_121 tez_100
  have h_loc_6176 := fun v : Place_1 k Φ => v.ord_div u0 (pow_ne_zero 2 first_variable_not_mem_ideal)
  simp only [Place_1.valuation_exponent_pow, Nat.cast_ofNat] at h_loc_6176
  have h0 := div_ne_zero u0 (pow_ne_zero 2 first_variable_not_mem_ideal)
  generalize (y + t) / (x - algebraMap k Φ a) ^ 2 = h at id h_loc_6176 h0
  have mul_vec_mem_ideal_1 : ∀ v, v ≠ O → 0 ≤ v.valuation_pow_degree_le_of_total_degree_le (y - t) + v.valuation_pow_degree_le_of_total_degree_le h := fun v wed_100 => by
    rw [← v.valuation_exponent_mul wei_121 h0, id]
    exact (domain_iff_le_exponent v le_rfl).1 ((hx.fg_adjoin_and_is_transcendence_basis _).1.reg v wed_100)
  have def_101 := fun v wed_100 => (domain_iff_le_exponent v le_rfl).1 ((hy v wed_100).fg_adjoin_and_is_transcendence_basis (t1 v wed_100))
  have ist_100 := fun v wed_100 => (domain_iff_le_exponent v le_rfl).1 ((hy v wed_100).add (t1 v wed_100))
  have h_loc_7324 := ((hb.add (matrix_submodule_bound_combined P ha)).exists_adjoin_coeffs_of_valuation_cover (add_self_eq_zero.not.2 exi_122)).2
  obtain ⟨R, prime_function_set, hR⟩ : ∃ R, R ≠ O ∧ R.valuation_pow_degree_le_of_total_degree_le (y - t) < R.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k Φ a) := by_contra fun n =>
    galois_valuation_estimate O ((y - t) / (x - algebraMap k Φ a)) (fun v wed_100 => (domain_iff_le_exponent v le_rfl).2 (by
      rw [v.ord_div wei_121 first_variable_not_mem_ideal, sub_nonneg]
      exact not_lt.1 fun s => n ⟨v, wed_100, s⟩)) (by rw [O.ord_div wei_121 first_variable_not_mem_ideal]; omega)
  have maximal_valuation_difference := def_101 R prime_function_set
  have scaled_corrections_mem_valuation_subring := (P.domain_condition_iff_valuation_le first_variable_not_mem_ideal).1 ha
  have intermediate_field_polynomial_condition_22 : P ≠ R := fun s => by
    have := mul_vec_mem_ideal_1 P h_ne_99
    rw [h_loc_6176, h_loc_7324, s] at this
    omega
  obtain ⟨T, s1, s2⟩ := exists_finset_covering_complex_roots (k := k) (x - algebraMap k Φ a)
  rw [exists_minor_with_bounded_coordinates_1.reg.map_ne_zero_and_degree_eq, log_product_ratio_le_matrix_bound, h2] at s2
  have mul_vec_eq_zero_of_det_ne_zero : ∀ U ⊆ T, ∑ v ∈ U, v.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k Φ a) ≤ 2 := fun U s =>
    (Finset.sum_le_sum_of_subset_of_nonneg s fun v wed_100 _ => ((s1 v).1 wed_100).le).trans s2.le
  have determinant_product_equations_of_pos : ({P, R} : Finset _) ⊆ T := Finset.insert_subset ((s1 P).2 scaled_corrections_mem_valuation_subring) (Finset.singleton_subset_iff.2 ((s1 R).2 (by omega)))
  have det_102 := mul_vec_eq_zero_of_det_ne_zero _ determinant_product_equations_of_pos
  rw [Finset.sum_pair intermediate_field_polynomial_condition_22] at det_102
  have hP : P.valuation_pow_degree_le_of_total_degree_le h = -2 := by rw [h_loc_6176]; omega
  have hO : O.valuation_pow_degree_le_of_total_degree_le h = 1 := by rw [h_loc_6176]; omega
  have weierstrass_invariants_and_torsion_mem : EquivariantDomainMap P h := fun v wed_100 => (domain_iff_le_exponent v le_rfl).2 (by
    by_cases distinguished_relation_term_1 : v = O
    · rw [distinguished_relation_term_1]; omega
    by_cases coordinate_function_1 : v = R
    · have := mul_vec_mem_ideal_1 R prime_function_set
      rw [coordinate_function_1]; omega
    have a1 := ist_100 v distinguished_relation_term_1
    by_cases h_loc_13373 : v ∈ T
    · have a2 := mul_vec_eq_zero_of_det_ne_zero _ (Finset.insert_subset h_loc_13373 determinant_product_equations_of_pos)
      rw [Finset.sum_insert (by simp [wed_100, coordinate_function_1]), Finset.sum_pair intermediate_field_polynomial_condition_22] at a2
      rw [s1] at h_loc_13373
      omega
    · rw [s1] at h_loc_13373
      rw [h_loc_6176]; omega)
  obtain ⟨U, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_finset_covering_complex_roots (k := k) h
  rw [weierstrass_invariants_and_torsion_mem.map_ne_zero_and_degree_eq, hP, ← Finset.add_sum_erase _ _ ((mem_subfield_of_algebraic_sequence O).2 (by omega)), hO] at triple_sub_one_mul_eq_zero
  obtain ⟨Q, hQ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := U.erase O) (f := fun v => v.valuation_pow_degree_le_of_total_degree_le h) (by omega)
  obtain ⟨h_le_8240, hQ⟩ := Finset.mem_erase.1 hQ
  have bracket_quadratic_form_le : Q.domain_vector_condition h 1 := (Q.domain_condition_iff_valuation_le h0).2 ((mem_subfield_of_algebraic_sequence Q).1 hQ)
  exact ⟨h, Q, _, ⟨weierstrass_invariants_and_torsion_mem, by omega, fun a s s' => by have := galois_valuation_estimate P a s; omega⟩, hP, (O.domain_condition_iff_valuation_le h0).2 hO.ge, bracket_quadratic_form_le,
    show Q.domain_vector_condition _ 1 from id ▸ ((hy Q h_le_8240).fg_adjoin_and_is_transcendence_basis (t1 Q h_le_8240)).mul bracket_quadratic_form_le, by rw [← evr_100, ← hl]; ring⟩

end
end AlgebraicCoordinates_1.C
