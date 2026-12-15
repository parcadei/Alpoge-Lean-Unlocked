import P.CompatibleLevelOperators_M65533
import P.LieNormBound_M15518
import P.HomIntertwinesAd_M13423
import P.ExistsExponentialSummability_M08397
import P.LocalComponentLifting_M38144
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data.MatrixTopology
open Matrix Filter Topology finite_scale_index.L NormedSpace
variable {n : ℕ} {L : IntegralLieBracket n} {x y Y Y' : Fin n → ℝ} {Q T : transform_compatible n ℝ} {s t : ℝ}
theorem height_bound_of_valuation_bounds (h : Q.PosDef) (h' : (Q * T).PosSemidef) : 0 ≤ T.trace := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint h (T := T) (by
    have : (Q * T)ᵀ = Q * T := h'.1
    rwa [transpose_mul, show Qᵀ = Q from h.1] at this)
  refine (c.tr id fun a m => ?_).trans_eq (congrArg trace c.id)
  obtain ⟨v, z, e⟩ := c.isolate_weight_component a m
  have := h'.dotProduct_mulVec_nonneg v
  rw [← mulVec_mulVec, e, mulVec_smul, dotProduct_smul] at this
  exact (mul_nonneg_iff_of_pos_right (h.dotProduct_mulVec_pos z)).1 this
theorem trace_chebyshev_inequality (c : AuxiliaryHypotheses Q T) {u v : ℝ → ℝ} (h : ∀ a b, 0 ≤ (u a - u b) * (v a - v b)) :
    (c.F u).trace * (c.F v).trace ≤ n * (c.F (u * v)).trace := by
  have k : ∀ p q r s : ℝ, (∀ a, 0 ≤ p * (u a * v a) - q * u a - r * v a + s * 1) →
      0 ≤ p * (c.F (u * v)).trace - q * (c.F u).trace - r * (c.F v).trace + s * n := fun p q r s h => by
    simpa only [map_add, map_sub, map_smul, map_one, trace_add, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul] using c.tr (p • (u * v) - q • u - r • v + s • 1) fun a _ => h a
  linarith [k n (c.F v).trace (c.F u).trace (c.F (u * v)).trace fun a => by
    linarith [k 1 (v a) (u a) (u a * v a) fun b => by linarith [h a b]]]
theorem eventually_pos_def_of_hermitian_1 {X : Type} [TopologicalSpace X] {M : X → transform_compatible n ℝ} (c : Continuous M) {a : X} (h : (M a).PosDef) :
    ∀ᶠ b in 𝓝 a, (M b).IsHermitian → (M b).PosDef := by
  refine ((isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v => 0 < v ⬝ᵥ M x *ᵥ v) fun v s => (isOpen_lt continuous_const (by fun_prop)).mem_nhds
      (h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere s one_ne_zero))).mono fun x a p =>
        .of_dotProduct_mulVec_pos p fun v d => ?_
  have := a _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  exact (mul_pos_iff_of_pos_left k).1 ((mul_pos_iff_of_pos_left k).1 this)
theorem exp_pi_ad_mul_vec (h : y ∈ homogeneous_system_of_integral_extension L) (v : complex_coordinate_condition n ℝ) : exp (ad L ℝ (Real.pi • y)) *ᵥ v = affine_map_intertwines L y *ᵥ v := by
  have h1 := congrArg (· *ᵥ v) h.1
  simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at h1
  rw [ad_smul_of_comm_ring, affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  generalize ad L ℝ y = A at h1
  refine dotProduct_eq _ _ fun u => ?_
  have d := fun t => ((analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A u v t).fun_add (((Real.hasDerivAt_sin t).fun_mul
    (analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A u (A *ᵥ v) t)).fun_add (((Real.hasDerivAt_cos t).const_add 1).fun_mul
      (analytic_on_complex_ball.G.has_deriv_at_matrix_exp_pairing A u (A *ᵥ A *ᵥ v) t)))).congr_deriv (g' := 0) (by rw [h1, mulVec_neg, dotProduct_neg]; ring)
  have := is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) Real.pi 0
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  rw [dotProduct_comm _ u, dotProduct_comm _ u, dotProduct_add, dotProduct_smul, smul_eq_mul]
  linarith
variable (L) in
def generated_degree_bound_one (x y : complex_coordinate_condition n ℝ) : ℝ := (affine_map_intertwines L x * affine_map_intertwines L y).trace
variable (L) in
def finrank_le_sum_local_contributions (y Y : complex_coordinate_condition n ℝ) : complex_coordinate_condition n ℝ := exp (ad L ℝ Y) *ᵥ y
def eval_product_coeff_relation (t a : ℝ) : ℝ := Real.exp (-2 * t * a)
theorem eval_add_eq_mul (s t : ℝ) : eval_product_coeff_relation s * eval_product_coeff_relation t = eval_product_coeff_relation (s + t) := funext fun a => (Real.exp_add _ _).symm.trans (by
  unfold eval_product_coeff_relation
  ring_nf)
theorem domain_iff_le_exponent : finrank_le_sum_local_contributions L y 0 = y := by rw [finrank_le_sum_local_contributions, ad_zero_2, NormedSpace.exp_zero, one_mulVec]
theorem generated_degree_symmetric : generated_degree_bound_one L x y = generated_degree_bound_one L y x := trace_mul_comm _ _
theorem smul_mem_of_ne_zero (p : subset_polynomial L y Y) (t : ℝ) : subset_polynomial L y (t • Y) := by rw [subset_polynomial, mulVec_smul, p, smul_neg]
theorem eventually_bounded_family_relation_of_mem_adjoin (h : x ∈ homogeneous_system_of_integral_extension L) : finite_type_of_open_fiber_point L x * (affine_map_intertwines L x * affine_map_intertwines L y) = finite_type_of_open_fiber_point L y := by
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, neg_mul, mul_assoc, ← mul_assoc (affine_map_intertwines L x), intertwiner_mul_self h.1, one_mul]
variable (h : y ∈ homogeneous_system_of_integral_extension L) (p : subset_polynomial L y Y)
include h
theorem bilinear_form_self_eq_dimension : generated_degree_bound_one L y y = n := by rw [generated_degree_bound_one, intertwiner_mul_self h.1, trace_one, Fintype.card_fin]
include p
theorem exists_iterate_stable_prime_subset (c : AuxiliaryHypotheses (finite_type_of_open_fiber_point L y) (ad L ℝ Y)) (t : ℝ) : affine_map_intertwines L (finrank_le_sum_local_contributions L y (t • Y)) = affine_map_intertwines L y * c.F (eval_product_coeff_relation t) := by
  have := (smul_mem_of_ne_zero p t).sq_le_sum_norm_pow_sq h rfl
  rw [show -ad L ℝ (t • Y) = c.F ((-t) • id) by rw [map_smul, c.id, ad_smul_of_comm_ring, neg_smul], c.exp, ← map_mul] at this
  rw [← one_mul (affine_map_intertwines L _), ← intertwiner_mul_self h.1, mul_assoc, finrank_le_sum_local_contributions, this]
  exact congrArg (fun f => affine_map_intertwines L y * c.F f) (funext fun a => (Real.exp_add _ _).symm.trans (congrArg Real.exp (by
    simp only [Pi.smul_apply, id, smul_eq_mul]
    ring)))
theorem exists_cone_parameters (c : AuxiliaryHypotheses (finite_type_of_open_fiber_point L y) (ad L ℝ Y)) (s t : ℝ) : generated_degree_bound_one L (finrank_le_sum_local_contributions L y (s • Y)) (finrank_le_sum_local_contributions L y (t • Y)) = (c.F (eval_product_coeff_relation (t - s))).trace := by
  rw [generated_degree_bound_one, exists_iterate_stable_prime_subset h p c t, show eval_product_coeff_relation t = eval_product_coeff_relation s * eval_product_coeff_relation (t - s) by rw [eval_add_eq_mul, add_sub_cancel], map_mul, ← mul_assoc (affine_map_intertwines L y),
    ← exists_iterate_stable_prime_subset h p, ← mul_assoc, show affine_map_intertwines L (finrank_le_sum_local_contributions L y (s • Y)) * _ = 1 from intertwiner_mul_self ((smul_mem_of_ne_zero p s).exp_adjoint_mem h).1, one_mul]
theorem conv (hx : x ∈ homogeneous_system_of_integral_extension L) {r : ℝ} (a : generated_degree_bound_one L x y < r) (b : generated_degree_bound_one L x (finrank_le_sum_local_contributions L y Y) < r) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    generated_degree_bound_one L x (finrank_le_sum_local_contributions L y (t • Y)) < r := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have h1 : ∀ f : ℝ → ℝ, (∀ a, 0 ≤ f a) → 0 ≤ (affine_map_intertwines L x * affine_map_intertwines L y * c.F f).trace := fun f hf => height_bound_of_valuation_bounds (fiber_matrix_pos_def hx) (by
    convert (fiber_matrix_pos_def h).posSemidef.conjTranspose_mul_mul_same (c.F (Real.sqrt ∘ f)) using 1
    rw [conjTranspose_eq_transpose_of_trivial, c.sym, mul_assoc (finite_type_of_open_fiber_point L y), ← map_mul, ← mul_assoc, eventually_bounded_family_relation_of_mem_adjoin hx]
    exact congrArg (fun f => finite_type_of_open_fiber_point L y * c.F f) (funext fun a => (Real.mul_self_sqrt (hf a)).symm))
  have h2 := h1 ((1 - t) • 1 + t • eval_product_coeff_relation 1 - eval_product_coeff_relation t) fun a => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-2 * 1 * a)) (sub_nonneg.2 t1) t0 (sub_add_cancel _ _)
    rw [Real.exp_zero, show (1 - t) • (0 : ℝ) + t • (-2 * 1 * a) = -2 * t * a by simp only [smul_eq_mul]; ring] at this
    exact sub_nonneg.2 this
  simp only [map_add, map_sub, map_smul, map_one, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc, ← exists_iterate_stable_prime_subset h p c,
    trace_add, trace_sub, trace_smul, one_smul] at h2
  exact (sub_nonneg.1 h2).trans_lt (convex_Iio r a b (sub_nonneg.2 t1) t0 (sub_add_cancel _ _))
theorem generated_product_le (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    generated_degree_bound_one L y (finrank_le_sum_local_contributions L y (s • Y)) * generated_degree_bound_one L (finrank_le_sum_local_contributions L y (s • Y)) (finrank_le_sum_local_contributions L y Y) ≤ n * generated_degree_bound_one L y (finrank_le_sum_local_contributions L y Y) := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have k : ∀ t, 0 ≤ t → Antitone (eval_product_coeff_relation t) := fun t t0 a b l =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left l (by linarith))
  have := trace_chebyshev_inequality c (u := eval_product_coeff_relation (s - 0)) (v := eval_product_coeff_relation (1 - s)) fun a b => (le_total a b).elim
    (fun l => mul_nonneg (sub_nonneg.2 (k _ (by linarith) l)) (sub_nonneg.2 (k _ (by linarith) l)))
    fun l => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (k _ (by linarith) l)) (sub_nonpos.2 (k _ (by linarith) l))
  rwa [eval_add_eq_mul, show s - 0 + (1 - s) = 1 - 0 by ring, ← exists_cone_parameters h p, ← exists_cone_parameters h p, ← exists_cone_parameters h p, zero_smul, one_smul, domain_iff_le_exponent] at this
theorem low : n + Y ⬝ᵥ finite_type_of_open_fiber_point L y *ᵥ Y ≤ generated_degree_bound_one L y (finrank_le_sum_local_contributions L y Y) := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have k : ∀ x : ℝ, 0 ≤ x → 2 + x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) := fun x x0 => by
    linarith [Real.quadratic_le_exp_of_nonneg x0, Real.add_one_le_exp (-x)]
  have := c.tr (eval_product_coeff_relation (1 - 0) + eval_product_coeff_relation (0 - 1) - (2 : ℝ) • 1 - (2 : ℝ) • (id * id)) fun a _ => by
    show 0 ≤ Real.exp _ + Real.exp _ - 2 * 1 - 2 * (a * a)
    rw [show -2 * (1 - 0) * a = -(2 * a) by ring, show -2 * (0 - 1) * a = 2 * a by ring]
    rcases le_total 0 a with l | l
    · linarith [k (2 * a) (by linarith)]
    · have := k (-(2 * a)) (by linarith)
      rw [neg_neg] at this
      linarith
  simp only [map_add, map_sub, map_smul, map_one, map_mul, c.id, trace_add, trace_sub, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, ← exists_cone_parameters h p c, zero_smul, one_smul, domain_iff_le_exponent, ← dot_killing_mul_vec_eq_trace_2] at this
  rw [generated_degree_symmetric (y := y)] at this
  rw [finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg]
  linarith
theorem inj (p' : subset_polynomial L y Y') (e : finrank_le_sum_local_contributions L y Y = finrank_le_sum_local_contributions L y Y') : Y = Y' := by
  obtain ⟨d⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (T := affine_map_intertwines L y * affine_map_intertwines L (finrank_le_sum_local_contributions L y Y)) (by
    rw [← show (finite_type_of_open_fiber_point L y)ᵀ = finite_type_of_open_fiber_point L y from (fiber_matrix_pos_def h).1, ← transpose_mul, eventually_bounded_family_relation_of_mem_adjoin h, show (finite_type_of_open_fiber_point L y)ᵀ = finite_type_of_open_fiber_point L y from (fiber_matrix_pos_def h).1, eventually_bounded_family_relation_of_mem_adjoin h]
    exact (fiber_matrix_pos_def (p.exp_adjoint_mem h)).1)
  have k : ∀ Z, subset_polynomial L y Z → finrank_le_sum_local_contributions L y Y = finrank_le_sum_local_contributions L y Z → d.F Real.log = ad L ℝ ((-2 : ℝ) • Z) := fun Z q e => by
    obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (q.sym h)
    have := exists_iterate_stable_prime_subset h q c 1
    rw [one_smul] at this
    refine c.ext' fun a _ v wed_100 => ?_
    rw [d.cont_diff_at_complex_linear_apply (a := eval_product_coeff_relation 1 a) (by rw [e, this, ← mul_assoc, intertwiner_mul_self h.1, one_mul, c.cont_diff_at_complex_linear_apply wed_100]), eval_product_coeff_relation, Real.log_exp, ad_smul_of_comm_ring,
      smul_mulVec, wed_100, smul_smul, mul_one]
  exact smul_right_injective _ (by norm_num) (ad_injective_1 h ((k Y p rfl).symm.trans (k Y' p' e)))
end finite_scale_index.analytic_matrix_data.MatrixTopology
