import P.MapZetaRatioInvAction_M68061
import P.PlaneCurveParametrizationData_M88167
import P.ExistsBoundedConjugateFields_M43489
import P.ExistsIntegralCommutatorExpansion_M49511

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
open Matrix SiegelGeometry int_102 NormedSpace
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over BoundedCentralizerWitness ThetaLevelHypotheses Pair rational_matrix_bound_2)
open polynomial_differentiation_condition_1 (eval_ratio_field_descent auxiliary_matrix_minor quadratic_forms_eq_sum_embeddings LieEndomorphismCompatibility IterateGrowthBounds commute_or_bounded_common_multiple)
open polynomial_differentiation_condition_1.A
variable {D : IsHypersurfacePresentation} {m g g' X Y : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a e' : transform_compatible m ℚ} {z A : transform_compatible m ℝ} {t : Fin 2 → transform_compatible D.n ℚ} {e : Fin 2 → transform_compatible m ℚ}
  {h : transform_compatible D.n ℝ} {x y v : complex_coordinate_condition D.n ℝ} {q : ℚ} {i : Fin 2} {l α : transform_compatible D.n ℚ}
theorem over_mul {n : ℕ} (b c : transform_compatible n ℚ) : bifiltration_and_deriv_compatibility_of_over (b * c) = bifiltration_and_deriv_compatibility_of_over b * bifiltration_and_deriv_compatibility_of_over c := map_mul rational_matrix_to_real_1 b c
theorem scalar_extension_trace (b : transform_compatible m ℚ) : (bifiltration_and_deriv_compatibility_of_over b).trace = b.trace := (AddMonoidHom.map_trace (Rat.castHom ℝ) b).symm
theorem matrix_pair_compatibility_1.r {b b' : transform_compatible m ℚ} (j : matrix_pair_compatibility_1 ψ b b') : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over b) (bifiltration_and_deriv_compatibility_of_over b') := (over_mul bᵀ ψ).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over j).trans (over_mul _ _))
section
variable (p : Pair D m ρ ψ a z t e)
include p
theorem twisted_conjugacy_transport (f : aeval_eq_zero_iff_of_prime_relation (t i) v = v) : Commute (optional_sum_weight ρ v) (bifiltration_and_deriv_compatibility_of_over (e i)) := by
  have := LinearMap.congr_fun ((Pi.basisFun ℝ _).ext (f₁ := LinearMap.mulRight ℝ (bifiltration_and_deriv_compatibility_of_over (e i)) ∘ₗ real_linear_combination ρ ∘ₗ (bifiltration_and_deriv_compatibility_of_over (1 + t i)).mulVecLin)
    (f₂ := LinearMap.mulLeft ℝ (bifiltration_and_deriv_compatibility_of_over (e i)) ∘ₗ real_linear_combination ρ ∘ₗ (bifiltration_and_deriv_compatibility_of_over (1 + t i)).mulVecLin) fun k => by
      have u : Pi.basisFun ℝ _ k = cartier_operator_of_perfect_field (Pi.single k 1) := funext fun j => by by_cases c : j = k <;> simp [cartier_operator_of_perfect_field, c]
      have := congrArg bifiltration_and_deriv_compatibility_of_over (((p.inv i).2.2.2.2.2.2 ((1 + t i) *ᵥ Pi.single k 1)).1 (by
        rw [mulVec_mulVec, mul_add, mul_one, (p.inv i).2.1, add_comm]))
      rwa [over_mul, over_mul, extend_sum_smul, ← map_rat_matrix_mul_vec, ← u] at this) ((2 : ℝ)⁻¹ • v)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mulVecLin_apply, rational_transform_eq (1 + _), map_add,
    map_one, mulVec_smul, add_mulVec, one_mulVec, show rational_matrix_to_real_1 (t i) *ᵥ v = v from f, ← two_smul ℝ v, inv_smul_smul₀ two_ne_zero] at this
theorem optional_weight_skew (v) : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) (optional_sum_weight ρ v) (-optional_sum_weight ρ v) := (weight_intertwine_neg p v).trans (mul_neg _ _).symm
theorem real_coordinate_skew (v) : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) (real_coordinate_matrix_1 ρ z v) (-real_coordinate_matrix_1 ρ z v) := by
  rw [matrix_pair_compatibility_1, real_coordinate_matrix_1, transpose_add, transpose_smul, add_mul, smul_mul_assoc, weight_intertwine_neg p, compatible_neg_iff_skew_adjoint.2 p.cm.2.2.2.2.1]; simp [mul_add, add_comm]
omit p in
theorem intertwine_coordinates {x'} (u : A * real_coordinate_matrix_1 ρ z x = real_coordinate_matrix_1 ρ z x' * A) : A * coordinate_exponent_2 ρ z x = coordinate_exponent_2 ρ z x' * A := by
  have : A * (Real.pi / 2) • real_coordinate_matrix_1 ρ z x = (Real.pi / 2) • real_coordinate_matrix_1 ρ z x' * A := by rw [mul_smul_comm, u, smul_mul_assoc]
  open scoped Matrix.Norms.Operator in exact SemiconjBy.exp_right this
theorem transported_idempotent_properties (u : PeriodUniformization ρ ψ a h (e i) e') : e' * e' = e' ∧ matrix_pair_compatibility_1 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨ist_101, ite_101, -⟩ := lift_inverse p u
  obtain ⟨-, -, -, evr_100, blm_100, def_100, -⟩ := p.inv i
  have k : bifiltration_and_deriv_compatibility_of_over e' = exists_alg_equiv_of_fixed_values ist_101 (bifiltration_and_deriv_compatibility_of_over (e i)) := by rw [← mul_one (bifiltration_and_deriv_compatibility_of_over e'), ← ite_101, ← mul_assoc, w]; rfl
  have j : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) A A⁻¹ := by rw [matrix_pair_compatibility_1, ← mul_one (_ * _), ← ite_101, ← mul_assoc, u.1]
  have j' : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) A⁻¹ A := by rw [matrix_pair_compatibility_1, ← congrArg (A⁻¹ᵀ * ·) u.1, ← mul_assoc, ← mul_assoc, ← transpose_mul, ite_101, transpose_one, one_mul]
  have d : e' * e' = e' := rational_matrix_to_real_injective ((over_mul _ _).trans (by rw [k, ← map_mul, ← over_mul, evr_100, ← k]; rfl))
  have c : bifiltration_and_deriv_compatibility_of_over a = exists_alg_equiv_of_fixed_values ist_101 (bifiltration_and_deriv_compatibility_of_over a) := show bifiltration_and_deriv_compatibility_of_over a = A * bifiltration_and_deriv_compatibility_of_over a * A⁻¹ by rw [u.2.1, mul_assoc, ite_101, mul_one]
  refine ⟨d, rational_matrix_to_real_injective ((over_mul _ _).trans (.trans ?_ (over_mul _ _).symm)), rational_matrix_to_real_injective ((over_mul _ _).trans (.trans ?_ (over_mul _ _).symm)),
    Nat.cast_injective (R := ℚ) (Rat.cast_injective (α := ℝ) ?_)⟩
  · have := (j.mul (matrix_pair_compatibility_1.r blm_100)).mul j'
    rw [← mul_assoc] at this
    exact (congrArg (fun E => matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) E E) k).mpr this
  · rw [k, c, ← map_mul, ← map_mul, ← over_mul, def_100, over_mul]
  · rw [← trace_eq_rank_of_idempotent_1 d, ← trace_eq_rank_of_idempotent_1 evr_100, ← scalar_extension_trace, ← scalar_extension_trace, k]
    exact (trace_mul_cycle A _ A⁻¹).trans (by rw [ist_101, one_mul])
omit p in
theorem bilinear_operation_bound (hh : h ∈ BoundedCentralizerWitness D) (c : bifiltration_and_deriv_compatibility_of_over l * h = h * bifiltration_and_deriv_compatibility_of_over (t i)) (f : aeval_eq_zero_iff_of_prime_relation l v = v) : ∃ w, h *ᵥ w = v ∧ aeval_eq_zero_iff_of_prime_relation (t i) w = w :=
  have I := lie_isomorphism_of_finite_family (finite_family_of_mem_centralizer hh)
  ⟨_, I.symm.matrix_evaluations_eq_on_domain v, by rw [← I.matrix_evaluations_eq_on_domain (aeval_eq_zero_iff_of_prime_relation _ _), aeval_eq_zero_iff_of_prime_relation, mulVec_mulVec _ h]; exact congrArg _ (by rw [← bifiltration_and_deriv_compatibility_of_over, ← c, ← mulVec_mulVec, I.symm.matrix_evaluations_eq_on_domain]; exact f)⟩
theorem commute_of_fixed_weight (hh : h ∈ BoundedCentralizerWitness D) (c : bifiltration_and_deriv_compatibility_of_over l * h = h * bifiltration_and_deriv_compatibility_of_over (t i)) (u : PeriodUniformization ρ ψ a h (e i) e') (f : aeval_eq_zero_iff_of_prime_relation l v = v) : Commute (optional_sum_weight ρ v) (bifiltration_and_deriv_compatibility_of_over e') := by
  obtain ⟨A, u, w⟩ := u
  obtain ⟨v, rfl, f'⟩ := bilinear_operation_bound hh c f
  exact (IsUnit.of_mul_eq_one _ (lift_inverse p u).2.1).mul_right_cancel (by
    rw [mul_assoc, w, ← mul_assoc, ← u.2.2, mul_assoc, (twisted_conjugacy_transport p f').eq, mul_assoc, ← u.2.2, ← mul_assoc, ← mul_assoc, w])
end
variable (ρ ψ a z y e q i l e') in
structure Ari_100 : Prop where
  id : e' * e' = e' ∧ matrix_pair_compatibility_1 ψ e' e' ∧ a * e' = e' * a ∧ e'.rank = (e i).rank
  adjoint_commutator_estimate : ∀ v, aeval_eq_zero_iff_of_prime_relation l v = v → Commute (optional_sum_weight ρ v) (bifiltration_and_deriv_compatibility_of_over e')
  ne : (ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)).Nonempty
  mv : ∀ x ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l), (∃ h ∈ BoundedCentralizerWitness D, h *ᵥ y = x ∧ PeriodUniformization ρ ψ a h (e i) e') ∧ real_coordinate_matrix_1 ρ z x ^ 2 * bifiltration_and_deriv_compatibility_of_over e' = -bifiltration_and_deriv_compatibility_of_over e' ∧
    Commute (bifiltration_and_deriv_compatibility_of_over e') (real_coordinate_matrix_1 ρ z x) ∧ bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x * bifiltration_and_deriv_compatibility_of_over e' = bifiltration_and_deriv_compatibility_of_over ψ * real_coordinate_matrix_1 ρ z x * bifiltration_and_deriv_compatibility_of_over e' ∧
    ∀ v ∈ D.pp x, aeval_eq_zero_iff_of_prime_relation l v = v → (optional_sum_weight ρ v ^ 2 * bifiltration_and_deriv_compatibility_of_over e').trace = q * quadratic_forms_eq_sum_embeddings D x v
variable (R : LieRepresentationData ρ ψ a z y t e X q)
include R
theorem zero_free_polydisc_iff_ring_bifiltration (hx : x ∈ D.X) : (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x).PosDef := algebraic_coordinates_of_mem R.pair.1 R.cut.2.1 R.pair.2.2 hx
theorem matrix_relation_of_mem (hx : x ∈ D.X) : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ * coordinate_exponent_2 ρ z x) (bifiltration_and_deriv_compatibility_of_over a) (-bifiltration_and_deriv_compatibility_of_over a) := by
  rw [matrix_pair_compatibility_1, ← mul_assoc, transpose_mul_eq_neg_mul R.pair.1, mul_neg, neg_mul, mul_assoc, mul_assoc, (commute_coordinate_exponent R.pair.1 (.refl _) (commute_of_representation R.pair.1 x).symm).eq]
theorem arithmetic_function_family_of_intertwining (n : LieEndomorphismCompatibility D Y α) (c : l * α = α * t i) (r : analytic_on_complex_ball.differential_height_family_condition D (bifiltration_and_deriv_compatibility_of_over l)) (u : PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e') : Ari_100 ρ ψ a e' z e y q i l := by
  have p := R.pair.1
  replace c := (over_mul _ _).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over c).trans (over_mul _ _))
  have cm := fun v => commute_of_fixed_weight (v := v) p n.2.1 c u
  have x0 : bifiltration_and_deriv_compatibility_of_over α *ᵥ y ∈ ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := ⟨(finite_family_of_mem_centralizer n.2.1).2 y R.cut.2.1, by
    rw [mulVec_mulVec, c, ← mulVec_mulVec]; exact congrArg _ (R.cut.2.2.2 i)⟩
  refine ⟨transported_idempotent_properties p u, cm, ⟨_, x0⟩, fun x hx => ?_⟩
  obtain ⟨v, -, rfl, f⟩ := exists_polynomial_inverse_family x0.1 hx.1
  replace f := f _ r hx.2 x0.2
  have complex_linear_part_basis : Commute (bifiltration_and_deriv_compatibility_of_over e') (bifiltration_and_deriv_compatibility_of_over a) := (over_mul _ _).symm.trans ((congrArg bifiltration_and_deriv_compatibility_of_over (transported_idempotent_properties p u).2.2.1.symm).trans (over_mul _ _))
  obtain ⟨A, u, w⟩ := u
  have u' := lift_mul_1 (lift_exp_ad p v) u
  have w' : bifiltration_and_deriv_compatibility_of_over e' * (exp (optional_sum_weight ρ v) * A) = exp (optional_sum_weight ρ v) * A * bifiltration_and_deriv_compatibility_of_over (e i) := by
    rw [← mul_assoc, ← (cm v f).exp_left.eq, mul_assoc, w, mul_assoc]
  have c' : bifiltration_and_deriv_compatibility_of_over l * (exp (ad D.L ℝ v) * bifiltration_and_deriv_compatibility_of_over α) = exp (ad D.L ℝ v) * bifiltration_and_deriv_compatibility_of_over α * bifiltration_and_deriv_compatibility_of_over (t i) := by
    rw [← mul_assoc, (Commute.exp_right (show Commute (bifiltration_and_deriv_compatibility_of_over l) _ from (r.1.2 v).trans (by rw [f]))).eq, mul_assoc, c, mul_assoc]
  have hh := bounded_centralizer_mul_mem (exp_ad_mem_centralizer v) n.2.1
  rw [mulVec_mulVec] at hx ⊢
  generalize exp (optional_sum_weight ρ v) * A = A at u' w'
  generalize exp (ad D.L ℝ v) * bifiltration_and_deriv_compatibility_of_over α = h at u' c' hh hx
  obtain ⟨ist_101, ite_101, -⟩ := lift_inverse p u'
  have two : real_coordinate_matrix_1 ρ z (h *ᵥ y) ^ 2 * bifiltration_and_deriv_compatibility_of_over e' = -bifiltration_and_deriv_compatibility_of_over e' := (IsUnit.of_mul_eq_one _ ite_101).mul_right_cancel (by
    rw [mul_assoc, neg_mul, w', ← mul_assoc, ← (SemiconjBy.pow_right (coordinate_matrix_intertwines p u' y) 2).eq, mul_assoc, ← mul_neg]
    exact congrArg _ (p.two i y R.cut.2.1 (R.cut.2.2.2 i)).1)
  refine ⟨⟨h, hh, rfl, A, u', w'⟩, two, commute_real_coordinate_matrix p complex_linear_part_basis (cm _ hx.2).symm, ?_, fun v complex_coordinate_components f => ?_⟩
  · rw [mul_assoc, mul_assoc, ← congrArg (coordinate_exponent_2 ρ z _ * ·) (LT.A.is_polynomial_map.exp_neg_quarter_turn ((mul_assoc _ _ _).symm.trans (sq (real_coordinate_matrix_1 ρ z _) ▸ two))),
      ← mul_assoc (coordinate_exponent_2 ρ z _), L.exp_mul_exp_neg, one_mul]
  obtain ⟨v, rfl, f'⟩ := bilinear_operation_bound hh c' f
  have I := lie_isomorphism_of_finite_family (finite_family_of_mem_centralizer hh)
  obtain ⟨s, b⟩ := complex_coordinate_components
  rw [show quadratic_forms_eq_sum_embeddings D _ _ = quadratic_forms_eq_sum_embeddings D y v from I.quadratic_forms_eq_sum_embeddings y v, ← R.fraction_field_evaluation.2.1 i v ⟨h⁻¹ *ᵥ s, by
    rw [← I.matrix_evaluations_eq_on_domain v, ← b, mulVecLin_apply, mulVecLin_apply, I.ad, ← mulVec_mulVec, ← mulVec_mulVec, I.matrix_evaluations_eq_on_domain]⟩ f', ← mul_one (_ * bifiltration_and_deriv_compatibility_of_over e'), ← ite_101,
    ← mul_assoc, mul_assoc _ _ A, w', ← mul_assoc, ← (SemiconjBy.pow_right (u'.2.2 v) 2).eq, mul_assoc A, trace_mul_cycle, ist_101, one_mul]
theorem exists_nonzero_unit_weight_parametrization : z ∈ Submodule.span ℝ {b | ∃ k ≤ m, Odd k ∧ b = bifiltration_and_deriv_compatibility_of_over a ^ k} := by
  have p := R.pair.1
  obtain ⟨P, k⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℝ (bifiltration_and_deriv_compatibility_of_over a)).le p.cm.2.2.2.2.2.1
  replace k : z = _ := k.symm.trans ((aeval_eq_aeval_mod_charpoly _ P).trans (Polynomial.aeval_eq_sum_range' (n := m + 1)
    (Nat.lt_succ_of_le ((Polynomial.natDegree_modByMonic_le P (charpoly_monic _)).trans_eq (by simp))) _))
  generalize P %ₘ (bifiltration_and_deriv_compatibility_of_over a).charpoly = P at k
  have j : -z = ∑ k ∈ Finset.range (m + 1), P.coeff k • (-bifiltration_and_deriv_compatibility_of_over a) ^ k := (is_unit_of_extended_map p).mul_left_cancel (by
    rw [← compatible_neg_iff_skew_adjoint.2 p.cm.2.2.2.2.1, k, transpose_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, matrix_pair_compatibility_1.pow ((transpose_mul_eq_neg_mul p).trans (mul_neg _ _).symm) k])
  rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℝ), two_smul, ← sub_neg_eq_add, j, k, ← Finset.sum_sub_distrib]
  refine sum_mem fun k b => ?_
  rcases k.even_or_odd with o | o <;> rw [o.neg_pow]
  · rw [sub_self]; exact zero_mem _
  · have := Submodule.subset_span (R := ℝ) (s := {b | ∃ k ≤ m, Odd k ∧ b = bifiltration_and_deriv_compatibility_of_over a ^ k}) ⟨k, Nat.le_of_lt_succ (Finset.mem_range.1 b), o, rfl⟩
    exact sub_mem (Submodule.smul_mem _ _ this) (Submodule.smul_mem _ _ (neg_mem this))
theorem trace_power_bound (V : Ari_100 ρ ψ a e' z e y q i l) {k : ℕ} (b : k ≤ m) : ((-a) ^ k * a ^ k * e').trace ≤ (X + 2) ^ (2 * (m * (1 + m) + m)) := by
  have p := R.pair.1
  obtain ⟨x, hx⟩ := V.ne
  have j : matrix_pair_compatibility_1 (bifiltration_and_deriv_compatibility_of_over ψ) (bifiltration_and_deriv_compatibility_of_over a) (-bifiltration_and_deriv_compatibility_of_over a) := (transpose_mul_eq_neg_mul p).trans (mul_neg _ _).symm
  have w := commute_coordinate_exponent p (.refl _) (commute_of_representation p x).symm
  obtain ⟨P, P', o, Q⟩ := exists_invertible_gram_factor_1 (zero_free_polydisc_iff_ring_bifiltration R hx.1)
  have log_product_ratio_le_matrix_bound : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have j' : matrix_pair_compatibility_1 (Pᵀ * P) (bifiltration_and_deriv_compatibility_of_over a) (-bifiltration_and_deriv_compatibility_of_over a) := Q ▸ matrix_relation_of_mem R hx.1
  have evr_100 := normalized_inverse_of_trace_bound o j' (by linarith) (T := X + 2) (by
    have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
    rw [neg_mul, trace_neg, ← over_mul, scalar_extension_trace]
    push_cast at this
    nlinarith [X.cast_nonneg (α := ℝ)])
  have blm_100 : ∀ k, has_normalized_inverse_data (X + 2) (k * (1 + m)) (exists_alg_equiv_of_fixed_values (mul_eq_one_comm.1 o) (bifiltration_and_deriv_compatibility_of_over a ^ k)) := fun k => by
    induction k with
    | zero => exact fun a b => by rw [pow_zero, map_one, one_apply]; split_ifs <;> simp
    | succ k ih => rw [pow_succ, map_mul, add_mul, one_mul, ← add_assoc]; exact ih.mul log_product_ratio_le_matrix_bound evr_100
  have := (weighted_sum_on_count_fibre (zero_free_polydisc_iff_ring_bifiltration R hx.1) (zero_free_polydisc_iff_ring_bifiltration R hx.1) (w.pow_left k).eq (j.pow k) ((over_mul _ _).symm.trans (congrArg bifiltration_and_deriv_compatibility_of_over V.id.1)) V.id.2.1.r
    ((V.mv x hx).2.2.1.smul_right _).exp_right).trans ((trace_mul_le_of_normalized_inverse o (j'.pow k) log_product_ratio_le_matrix_bound (blm_100 k)).trans (pow_le_restrict_scalars log_product_ratio_le_matrix_bound (b := 2 * (m * (1 + m) + m)) (by nlinarith)))
  rw [rational_transform_eq a, rational_transform_eq e', ← map_neg, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← rational_transform_eq, scalar_extension_trace] at this
  exact_mod_cast this

end finite_scale_index.is_adjoint_weight_basis.AnalyticMatrixFamily
