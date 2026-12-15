import P.ExistsCompatibleLevelOperators_M83538
import P.ExistsAlgEquivOfFixedValues_M79296
import P.OneMatrixAction_M12715

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.K
open Matrix IsHypersurfacePresentation Filter
open L (lift_mul_eq_lift_add lift_mul_inv_and_inv_mul matrix_lift_one)
open multivariate_polynomial_analytic_hypothesis (Ari_100 Eqv pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {p d d' M n : ℕ} {α β : transform_compatible D.n ℚ} {a b k : transform_compatible D.n (EventuallyRingHom p)} {q : prime_matrix_type p}
theorem is_integral_adjoin_iff_monic_eval_eq_zero {α : transform_compatible n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem weighted_pullback_self_iff : WeightedPullbackData D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α) ∧
    ∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨is_integral_adjoin_iff_monic_eval_eq_zero.2 h4 i j, is_integral_adjoin_iff_monic_eval_eq_zero.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (h4 i j).1, is_integral_adjoin_iff_monic_eval_eq_zero.1 fun i j => (h4 j i).2⟩
theorem mul_inv_eq_one_of_weighted_pullback (h : WeightedPullbackData D D d α) : α * α⁻¹ = 1 := (weighted_pullback_self_iff.1 h).2.1
theorem inv_mul_of_weighted_pullback (h : WeightedPullbackData D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (mul_inv_eq_one_of_weighted_pullback h)
theorem exists_left_inverse_pullback (h : WeightedPullbackData D D d α) : WeightedPullbackData D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := weighted_pullback_self_iff.1 h
  exact ⟨h0, h3, _, h2, h1, inv_mul_of_weighted_pullback h, fun i j => ⟨is_integral_adjoin_iff_monic_eval_eq_zero.2 h5 i j, is_integral_adjoin_iff_monic_eval_eq_zero.2 h4 j i⟩⟩
theorem weighted_pullback_comp (h : WeightedPullbackData D D d α) (h' : WeightedPullbackData D D d' β) : WeightedPullbackData D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining, ⟨A', level_subgroup_of_matrix_and_polynomial⟩, B', polynomial_bound_of_joint_filtration⟩ := weighted_pullback_self_iff.1 h'
  rw [weighted_pullback_self_iff, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 symmetric_shear_conjugation, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], homogenize_mul_2 h2 g2, homogenize_mul_2 lift_compatibility_of_intertwining h3,
    ⟨A * A', by rw [coordinate_map_mul_vec, h4, level_subgroup_of_matrix_and_polynomial, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [coordinate_map_mul_vec, h5, polynomial_bound_of_joint_filtration, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem weighted_pullback_self (h : 0 < d) : WeightedPullbackData D D d 1 := ⟨h, hom_one_coeff, 1, hom_one_coeff, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_congruence_image_iff {γ : matrix_transformation_group D.n} : γ ∈ D.norm_kronecker_eq_mul M ↔ real_matrix_condition D.L D.y₀ γ ∧ ConjugatePeriodLattice M γ.1 1 := (L.canonical_heights D M).1 γ
theorem matrix_cast_mul_1 (γ δ : matrix_transformation_group n) : inv_height_bound_iff_mul_mem (γ * δ) = inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem δ := lift_mul_eq_lift_add γ δ
theorem matrix_mul_inv_and_inv_mul (γ : matrix_transformation_group n) : (inv_height_bound_iff_mul_mem γ)⁻¹ = inv_height_bound_iff_mul_mem γ⁻¹ := inv_eq_right_inv (lift_mul_inv_and_inv_mul γ).1
theorem matrix_action_eq_arithmetic_action (γ : matrix_transformation_group D.n) (y : complex_coordinate_condition D.n ℝ) : trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y = arithmeticAction_1 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complex_matrix_eq_int_cast (γ : matrix_transformation_group n) : intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_lift_mul_2 (α β : transform_compatible n ℚ) : intermediate_field_of_polynomial_hypotheses (α * β) = intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem transform_single_one : intermediate_field_of_polynomial_hypotheses (1 : transform_compatible n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem exists_intertwining_congruence_element {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : WeightedPullbackData D D 1 (inv_height_bound_iff_mul_mem γ) := by
  have k : ∀ γ ∈ D.norm_kronecker_eq_mul M, D.Hom D (inv_height_bound_iff_mul_mem γ) := fun γ h => ((L.canonical_heights D M).2 γ (mem_congruence_image_iff.1 h).1).2.2
  rw [weighted_pullback_self_iff, matrix_mul_inv_and_inv_mul, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (lift_mul_inv_and_inv_mul γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem generated_le_of_subset {M' : ℕ} (h : M ∣ M') : D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M := fun _ u =>
  mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_congruence_image_iff.1 u).2 i j)⟩
theorem representation_ext : Function.Injective (pairing_condition_of_abs_det_le : transform_compatible n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem det_bound_one : pairing_condition_of_abs_det_le (1 : transform_compatible n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem transformation_condition_of_mem (h : WeightedPullbackData D D d α) {A B : transform_compatible D.n ℤ} (e : pairing_condition_of_abs_det_le A = α) (e' : pairing_condition_of_abs_det_le B = α⁻¹) : ∃ γ, real_matrix_condition D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := weighted_pullback_self_iff.1 h
  have i : A * B = 1 := representation_ext (by rw [coordinate_map_mul_vec, e, e', h1, det_bound_one])
  let γ : matrix_transformation_group D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, arithmeticAction_1 γ y = trdeg_of_independent_coordinate_polynomials α y := fun y => e ▸ (matrix_action_eq_arithmetic_action γ y).symm
  have z : ∀ x, pairing_condition_of_abs_det_le (ad D.L ℤ x) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) := fun x => by
    ext i j; simp [pairing_condition_of_abs_det_le, ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => representation_ext ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((action_iff_mul_action _ _ y).symm.trans (by rw [h1, trace_one_ne_zero_of_finite_extension]))⟩⟩, rfl⟩
  rw [coordinate_map_mul_vec, coordinate_map_mul_vec, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem exists_conjugate_of_deeper_level (h : WeightedPullbackData D D d α) {δ : matrix_transformation_group D.n} (u : δ ∈ D.norm_kronecker_eq_mul (M * d ^ 2)) : ∃ γ ∈ D.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ = α⁻¹ * inv_height_bound_iff_mul_mem δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := weighted_pullback_self_iff.1 h
  have k : ∀ δ ∈ D.norm_kronecker_eq_mul (M * d ^ 2), ∃ Z : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le (1 + (M : ℤ) • Z) = α⁻¹ * inv_height_bound_iff_mul_mem δ * α := fun δ u => by
    choose Z int_109 using (mem_congruence_image_iff.1 u).2
    have e : inv_height_bound_iff_mul_mem δ = 1 + ((M : ℚ) * d ^ 2) • pairing_condition_of_abs_det_le (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
      rw [← det_bound_one]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, inv_height_bound_iff_mul_mem, pairing_condition_of_abs_det_le, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, inv_mul_of_weighted_pullback h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (pairing_condition_of_abs_det_le B * pairing_condition_of_abs_det_le (of Z) * pairing_condition_of_abs_det_le A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := transformation_condition_of_mem (weighted_pullback_comp (weighted_pullback_comp (exists_left_inverse_pullback h) (exists_intertwining_congruence_element u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, matrix_mul_inv_and_inv_mul, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_congruence_image_iff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg pairing_condition_of_abs_det_le g2).trans e⟩
theorem matrix_transform_mul_inverse (h : WeightedPullbackData D D d α) : skew_adjoint_of_hermitian_contraction p α * skew_adjoint_of_hermitian_contraction p α⁻¹ = 1 := by rw [← local_matrix_map_mul, mul_inv_eq_one_of_weighted_pullback h, endpoint_order_one]
theorem pullback_factor_inv_mul (h : WeightedPullbackData D D d α) : skew_adjoint_of_hermitian_contraction p α⁻¹ * skew_adjoint_of_hermitian_contraction p α = 1 := mul_eq_one_comm.1 (matrix_transform_mul_inverse h)
theorem inv_skew_adjoint_eq (h : WeightedPullbackData D D d α) : (skew_adjoint_of_hermitian_contraction p α)⁻¹ = skew_adjoint_of_hermitian_contraction p α⁻¹ := inv_eq_right_inv (matrix_transform_mul_inverse h)
theorem padic_norm_nat_cast_pos (q : prime_matrix_type p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem cartier_of_period_data (h : WeightedPullbackData D D d α) : CartierOperator q ‖(d : ℚ_[q.1.1])‖⁻¹ (skew_adjoint_of_hermitian_contraction p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := weighted_pullback_self_iff.1 h
  have := cartier_operator_of_integer_matrix (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (padic_norm_nat_cast_pos q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem unit_condition_iff_cartier : matrix_congruent_at_level 1 a 0 ↔ ∀ q, CartierOperator q 1 a := by simp only [valuation_condition_iff_cartier_1, sub_zero, Nat.cast_one, norm_one]
theorem cartier_operator_sub_inverses {a' b' : transform_compatible D.n (EventuallyRingHom p)} {r : ℝ} (h : CartierOperator q r (a - b)) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : CartierOperator q 1 a') (i' : CartierOperator q 1 b') : CartierOperator q r (a' - b') := by
  have := (i.mul h.symm one_pos.le tendsto_inv_pow_at_top_zero).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem lift_congruent_one {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) (hp : p.Prime) : matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) 1 := by
  choose Z int_109 using (mem_congruence_image_iff.1 h).2
  rw [← endpoint_order_one, ← det_bound_one]
  exact matrix_congruent_of_equiv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (int_109 i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, inv_height_bound_iff_mul_mem, pairing_condition_of_abs_det_le, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem eventually_distance_bound_of_rationality (hp : p.Prime) (q : prime_matrix_type p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem uniform_bound_of_projective_generators (hp : p.Prime) (u : ℕ → transform_compatible n (EventuallyRingHom p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → matrix_congruent_at_level M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → matrix_congruent_at_level M (u M) a := by
  have k : ∀ i j (q : prime_matrix_type p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (eventually_distance_bound_of_rationality hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (padic_norm_nat_cast_pos q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (eventually_distance_bound_of_rationality hp q m)
    exact (valuation_condition_iff_cartier_1.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((valuation_condition_iff_cartier_1.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem weighted_sum_on_count_fibre (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : prime_matrix_type p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, valuation_eq_uniformizer_pow_2 hp, one_pow, one_mul]⟩

variable (D p) in
def SubspaceDivisorData : Set (transform_compatible D.n (EventuallyRingHom p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.norm_kronecker_eq_mul 3, matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) k}
theorem cartier_operator_of_transform (γ : matrix_transformation_group n) : CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) := cartier_operator_of_integer_matrix γ.1
theorem weighted_homogeneous_integral_criterion (h : k ∈ SubspaceDivisorData D p) : CartierOperator q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (valuation_condition_iff_cartier_1.1 e q).symm.cartier_of_sub (padic_inv_norm_le_of_dvd q 1) (cartier_operator_of_transform γ)
theorem adjoint_mem_divisor_data {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul 3) : skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) ∈ SubspaceDivisorData D p := fun _ _ _ =>
  ⟨γ, h, valuation_condition_iff_cartier_1.2 fun _ => cartier_sub_self (norm_nonneg _)⟩
theorem one_add_sqrt_le_two : 1 ∈ SubspaceDivisorData D p := by simpa only [show inv_height_bound_iff_mul_mem (1 : matrix_transformation_group D.n) = 1 from matrix_lift_one, endpoint_order_one] using adjoint_mem_divisor_data (p := p) (D.norm_kronecker_eq_mul 3).one_mem
theorem divisor_data_mul_left_right (h : a ∈ SubspaceDivisorData D p) (h' : b ∈ SubspaceDivisorData D p) : a * b ∈ SubspaceDivisorData D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, valuation_condition_iff_cartier_1.2 fun q => by
    rw [matrix_cast_mul_1, local_matrix_map_mul]; exact (valuation_condition_iff_cartier_1.1 e q).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 e' q) (norm_nonneg _) (cartier_operator_of_transform γ) (weighted_homogeneous_integral_criterion h')⟩
theorem fiber_mem_of_subspace_divisor (h : k ∈ SubspaceDivisorData D p) : k ∈ fib_100 D p := ⟨1, 1, k, orbit_approximation_even_scale, by rw [endpoint_order_one, one_mul], h⟩
theorem skew_adjoint_mem_fiber (h : WeightedPullbackData D D d α) : skew_adjoint_of_hermitian_contraction p α ∈ fib_100 D p := ⟨d, α, 1, h, (mul_one _).symm, one_add_sqrt_le_two⟩
variable [Fact p.Prime]
theorem prod_vars_is_homogeneous : p.Prime := Fact.out
theorem exists_bihomogeneous_relations (h : WeightedPullbackData D D d α) (u : k ∈ SubspaceDivisorData D p) : ∃ γ ∈ D.norm_kronecker_eq_mul 3, ∃ k' ∈ SubspaceDivisorData D p, k * skew_adjoint_of_hermitian_contraction p α = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.norm_kronecker_eq_mul 3, f γ.1 = r ∧ matrix_congruent_at_level M (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ)) k := by
    by_contra! z
    choose m m0 com_124 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => com_124 r)
    exact z _ γ v rfl (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 e q).mono (padic_norm_le_of_dvd q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, bounded_polynomial_projection, -, exi_145⟩ := weighted_sum_on_count_fibre (p := p) prod_vars_is_homogeneous h.1
  refine ⟨γ, v, skew_adjoint_of_hermitian_contraction p α⁻¹ * (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ⁻¹) * k) * skew_adjoint_of_hermitian_contraction p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← local_matrix_map_mul, ← local_matrix_map_mul, mul_assoc _ α, mul_inv_eq_one_of_weighted_pullback h, mul_one, ← matrix_mul_inv_and_inv_mul, mul_inv_eq_one_of_weighted_pullback (exists_intertwining_congruence_element v), endpoint_order_one,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (bounded_polynomial_projection.pow_left 2))
  obtain ⟨γ', v', g⟩ := exists_conjugate_of_deeper_level h (M := 3) (δ := γ⁻¹ * δ) (mem_congruence_image_iff.2 ⟨(mem_congruence_image_iff.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', valuation_condition_iff_cartier_1.2 fun q => ?_⟩
  rw [g, local_matrix_map_mul, local_matrix_map_mul, matrix_cast_mul_1, local_matrix_map_mul, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (padic_norm_nat_cast_pos q h.1).ne'
  exact (((cartier_of_period_data (exists_left_inverse_pullback h)).mul ((cartier_operator_of_transform γ⁻¹).mul (valuation_condition_iff_cartier_1.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (cartier_of_period_data h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, exi_145]; field_simp))
theorem mul_mem_fiber_index (h : a ∈ fib_100 D p) (h' : b ∈ fib_100 D p) : a * b ∈ fib_100 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := exists_bihomogeneous_relations g1 h2
  exact ⟨_, _, _, weighted_pullback_comp h1 (weighted_pullback_comp (exists_intertwining_congruence_element v) g1), by rw [mul_assoc, ← mul_assoc k, e, local_matrix_map_mul α, mul_assoc, mul_assoc], divisor_data_mul_left_right w g2⟩
theorem cartier_operator_and_inv (h : k ∈ exists_subgroup_matrix_decomposition D p M) : CartierOperator q 1 k := (valuation_condition_iff_cartier_1.1 h.2.1 q).cartier_of_sub (padic_inv_norm_le_of_dvd q M) one_out_action_eq_self
theorem one_mem_matrix_set : 1 ∈ exists_subgroup_matrix_decomposition D p M := ⟨fiber_mem_of_subspace_divisor one_add_sqrt_le_two, valuation_condition_iff_cartier_1.2 fun _ => cartier_sub_self (norm_nonneg _), unit_condition_iff_cartier.2 fun _ => by
  rw [_root_.inv_one]; exact one_out_action_eq_self⟩
theorem mul_mem_matrix_set (h : a ∈ exists_subgroup_matrix_decomposition D p M) (h' : b ∈ exists_subgroup_matrix_decomposition D p M) : a * b ∈ exists_subgroup_matrix_decomposition D p M :=
  ⟨mul_mem_fiber_index h.1 h'.1, valuation_condition_iff_cartier_1.2 fun q => by
    simpa only [mul_one] using (valuation_condition_iff_cartier_1.1 h.2.1 q).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 h'.2.1 q) (norm_nonneg _) (cartier_operator_and_inv h) one_out_action_eq_self,
    unit_condition_iff_cartier.2 fun q => by rw [Matrix.mul_inv_rev]; exact (unit_condition_iff_cartier.1 h'.2.2 q).definable_matrix_mul_eq_one (unit_condition_iff_cartier.1 h.2.2 q)⟩
theorem projection_mem_subgroup {j : ℕ} (h : WeightedPullbackData D D (p ^ j) β) (e : integral_matrix_polynomial_bound.Eqv p 3 β 1) : skew_adjoint_of_hermitian_contraction p β ∈ exists_subgroup_matrix_decomposition D p 3 :=
  ⟨skew_adjoint_mem_fiber h, by rw [← endpoint_order_one]; exact matrix_congruent_of_equiv prod_vars_is_homogeneous e, unit_condition_iff_cartier.2 fun q => by
    rw [inv_skew_adjoint_eq h]; exact (cartier_of_period_data (exists_left_inverse_pullback h)).mono (by rw [Nat.cast_pow, norm_pow, valuation_eq_uniformizer_pow_2 prod_vars_is_homogeneous, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem curve_point_vanishing_of_fiber_hypotheses : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three prod_vars_is_homogeneous).2 h3.ne
theorem invariant_subspace_of_filtration (h : k ∈ SubspaceDivisorData D p) : ∃ k' ∈ SubspaceDivisorData D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : matrix_transformation_group D.n, skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ⁻¹) = 1 := fun γ => by
    rw [← local_matrix_map_mul, show inv_height_bound_iff_mul_mem γ * inv_height_bound_iff_mul_mem γ⁻¹ = 1 from (lift_mul_inv_and_inv_mul γ).1, endpoint_order_one]
  obtain ⟨k', e'⟩ := uniform_bound_of_projective_generators prod_vars_is_homogeneous (fun M => skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem (γ M)⁻¹)) fun M M' m c l => valuation_condition_iff_cartier_1.2 fun q =>
    cartier_operator_sub_inverses ((valuation_condition_iff_cartier_1.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((valuation_condition_iff_cartier_1.1 (e M' m c) q).symm.mono
      (padic_norm_le_of_dvd q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (cartier_operator_of_transform _) (cartier_operator_of_transform _)
  have w : k' ∈ SubspaceDivisorData D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => valuation_condition_iff_cartier_1.2 fun q => i (γ M) ▸ (valuation_condition_iff_cartier_1.1 (e M l.1 l.2.2) q).coeff_mul_sub_extremes_mem
    (valuation_condition_iff_cartier_1.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (cartier_operator_of_transform _) (weighted_homogeneous_integral_criterion w)).symm⟩
theorem mem_third_level_of_subspace_divisor (h : k ∈ SubspaceDivisorData D p) : k ∈ exists_subgroup_matrix_decomposition D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (curve_point_vanishing_of_fiber_hypotheses h3); let ⟨_, w, i⟩ := invariant_subspace_of_filtration h3 h
  ⟨fiber_mem_of_subspace_divisor h, valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 e q).symm.trans (valuation_condition_iff_cartier_1.1 (lift_congruent_one u prod_vars_is_homogeneous) q), unit_condition_iff_cartier.2 fun _ => inv_eq_right_inv i ▸ weighted_homogeneous_integral_criterion w⟩
theorem fiber_mul_inv_and_mem (h : a ∈ fib_100 D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ fib_100 D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := invariant_subspace_of_filtration h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, inv_skew_adjoint_eq h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, matrix_transform_mul_inverse h1], mul_mem_fiber_index (fiber_mem_of_subspace_divisor w) (skew_adjoint_mem_fiber (exists_left_inverse_pullback h1))⟩
theorem mul_inv_of_mem_fiber (h : a ∈ fib_100 D p) : a * a⁻¹ = 1 := (fiber_mul_inv_and_mem h3 h).1
theorem inv_mul_of_mem_fiber (h : a ∈ fib_100 D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (mul_inv_of_mem_fiber h3 h)
theorem inv_mem_matrix_set (h : k ∈ exists_subgroup_matrix_decomposition D p M) : k⁻¹ ∈ exists_subgroup_matrix_decomposition D p M :=
  ⟨(fiber_mul_inv_and_mem h3 h.1).2, valuation_condition_iff_cartier_1.2 fun q => cartier_operator_sub_inverses (valuation_condition_iff_cartier_1.1 h.2.1 q) (norm_nonneg _) (inv_mul_of_mem_fiber h3 h.1) (mul_one 1) (unit_condition_iff_cartier.1 h.2.2 q) one_out_action_eq_self,
    unit_condition_iff_cartier.2 fun _ => (inv_eq_left_inv (mul_inv_of_mem_fiber h3 h.1)).symm ▸ cartier_operator_and_inv h⟩
theorem exists_extension_matrix_data (v : good_reduction_at D p) (h : a ∈ fib_100 D p) : ∃ d α, Nat.Coprime d p ∧ WeightedPullbackData D D d α ∧ skew_adjoint_of_hermitian_contraction p α * a ∈ exists_subgroup_matrix_decomposition D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, lift_compatibility_of_intertwining, rfl⟩ := v d α h1
  exact ⟨d', _, c, exists_left_inverse_pullback g1, by
    rw [local_matrix_map_mul, ← mul_assoc, ← mul_assoc, pullback_factor_inv_mul g1, one_mul]; exact mul_mem_matrix_set (projection_mem_subgroup g2 lift_compatibility_of_intertwining) (mem_third_level_of_subspace_divisor h3 h2)⟩
omit h3 in
theorem exists_witness_of_equiv_pullbacks (h : WeightedPullbackData D D d α) (c : d.Coprime p) (m : 0 < M) (com_124 : M.Coprime p) (u : skew_adjoint_of_hermitian_contraction p α ∈ exists_subgroup_matrix_decomposition D p M) :
    ∃ γ ∈ D.norm_kronecker_eq_mul M, α = inv_height_bound_iff_mul_mem γ := by
  have k : ∀ α : transform_compatible D.n ℚ, (∃ A, pairing_condition_of_abs_det_le A = (d : ℚ) • α) → (∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) → ∃ A, pairing_condition_of_abs_det_le A = α := fun α e i => by
    have := is_integral_adjoin_iff_monic_eval_eq_zero (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := weighted_pullback_self_iff.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => cartier_operator_and_inv u
  obtain ⟨B, e'⟩ := k _ h5 fun q => inv_skew_adjoint_eq (p := p) h ▸ unit_condition_iff_cartier.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := transformation_condition_of_mem h e e'
  exact ⟨γ, mem_congruence_image_iff.2 ⟨g, germ_bound_of_coordinate_lifts m com_124 (by rw [e, det_bound_one, endpoint_order_one]; exact u.2.1)⟩, e.symm⟩

end finite_scale_index.RankedValueSpace.K
