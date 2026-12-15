import P.AdjoinGeneratorComparison_M88285

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.U
open Matrix finite_scale_index.L
open W (bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation rational_matrix_bound_2 WronskianValuationBounds ThetaLevelHypotheses SubspaceDivisorData GermExpressionBound valuative_differential_condition)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates BoundedLieFiltration Dual OrbitChartFamily PolynomialExpressionBound transfer_invariant_valuation_predicate mem_orbit_chart_family_iff orbit_chart_family_le orbit_chart_family_antitone mem_orbit_chart_family_self approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix summand_witt_lift matrix_family_regular_at quotient_mk_eq_of_eventually_eq exists_image_pair_of_cartier)
open scoped N.monodromy_comparison_condition
open NormedSpace (exp)
variable {n : ℕ} {D : IsHypersurfacePresentation} {x x' y u v : complex_coordinate_condition D.n ℝ} {P P' γ : matrix_transformation_group D.n} {T : ℝ}

theorem mab_100 (hy : y ∈ D.X) (hu : u ∈ homogeneous_system_of_integral_extension D.L) (d : 𝐐[D, y] (u - y) (u - y) < 2 / 3) : u ∈ D.X := by
  have p := mem_homogeneous_system_1 hy
  have C := matrix_reduction_of_auxiliary_bounds hy
  obtain ⟨Y, a, z, b, t, e⟩ := operator_relations_of_anticommutation p hu
  suffices k : z = y by
    rw [e, k]
    exact exp_ad_mem Y hy
  obtain ⟨-, e1, e2, -⟩ := a.ex p
  have tendsto_padic_of_pow_dvd_sub : affine_map_intertwines D.L y *ᵥ z = z := t ▸ affine_matrix_mul_vec_self
  have local_condition_of_not_dvd : exp (-ad D.L ℝ Y) *ᵥ z = coordinate_field_condition_matrix D y u := by
    show _ = affine_map_intertwines D.L y *ᵥ u
    rw [e, ← tendsto_padic_of_pow_dvd_sub, mulVec_mulVec z (exp (ad D.L ℝ Y)), e1, ← mulVec_mulVec, hom_200 p, tendsto_padic_of_pow_dvd_sub]
  have bu : exp (-ad D.L ℝ Y) *ᵥ u = z := by rw [e, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]
  have zero_free_polydisc_iff_ring_bifiltration := e2.posSemidef.dotProduct_mulVec_nonneg (u - z)
  rw [← mulVec_mulVec, mulVec_sub, bu, local_condition_of_not_dvd] at zero_free_polydisc_iff_ring_bifiltration
  replace zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration.trans_eq (quotient_mk_eq_of_eventually_eq y (u - z) (z - coordinate_field_condition_matrix D y u)).symm
  replace tendsto_padic_of_pow_dvd_sub : coordinate_field_condition_matrix D y z = z := tendsto_padic_of_pow_dvd_sub
  have shifted_commutator_sandwich_eq_zero : 𝐐[D, y] u (coordinate_field_condition_matrix D y u) = 𝐐[D, y] z z := by
    rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq, C.sq, tendsto_padic_of_pow_dvd_sub, e]
    exact congrArg _ ((auxiliary_minor_bound D).iso Y z z)
  have mul_106 := C.approximate_quadratic_form_invariant z u
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := C.quadratic_sub_le (u - y) (coordinate_field_condition_matrix D y (u - y))
  have scaled_product_le_scaled_sq := C.quadratic_sub_le (u - z) (u - y)
  rw [tendsto_padic_of_pow_dvd_sub] at mul_106
  rw [C.approximate_quadratic_form_invariant, map_sub (coordinate_field_condition_matrix D y), show coordinate_field_condition_matrix D y y = y from affine_matrix_mul_vec_self, sub_sub_sub_cancel_right] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  rw [sub_sub_sub_cancel_left] at scaled_product_le_scaled_sq
  generalize 𝐐[D, y] (u - y) (u - y) = δ at d ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
  have connected_invariant_open_comparison : 𝐐[D, y] (y - z) (y - z) < 4 := by
    generalize 𝐐[D, y] (y - z) (y - z) = ε at scaled_product_le_scaled_sq ⊢
    simp only [map_sub, LinearMap.sub_apply, C.approximate_quadratic_form_invariant, C.approximate_quadratic_form_comm (coordinate_field_condition_matrix D y u) u, C.approximate_quadratic_form_comm u z] at zero_free_polydisc_iff_ring_bifiltration ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
    linarith
  refine sta_101 p b t fun k => ?_
  obtain ⟨v, v0, k⟩ := exists_mulVec_eq_zero_iff.2 k
  rw [← ad_sub_1, add_mulVec, ofNat_mulVec, pow_two, ← mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg, ← neg_smul] at k
  have card_orthogonal_set_le := C.power_series_lift_of_generators (y - z) ⁅y - z, v⁆
  rw [show ⁅y - z, ⁅y - z, v⁆⁆ = _ from k, approximate_quadratic_form_smul_diag] at card_orthogonal_set_le
  have differential_generating_system_seven := mul_le_mul_of_nonneg_left (C.power_series_lift_of_generators (y - z) v) (C.dot_mul_vec_nonneg_of_mem (y - z))
  nlinarith [mul_lt_mul_of_pos_right (mul_self_lt_mul_self (C.dot_mul_vec_nonneg_of_mem _) connected_invariant_open_comparison) (C.quadratic_form_pos v0)]

theorem bounded_ratio_multiplier_of_joint_hypotheses {g : transform_compatible D.n ℝ} (H : ∀ u v : complex_coordinate_condition D.n ℝ, g *ᵥ ⁅u, v⁆ = ⁅g *ᵥ u, g *ᵥ v⁆) : SurjectiveParabolicLieEndomorphism D.L g := fun u =>
  mulVec_injective (funext fun v => (mulVec_mulVec v _ _).symm.trans ((H u v).trans (mulVec_mulVec v _ _)))

theorem exists_witness_of_equiv_pullbacks (H : SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates ℝ γ)) (m : x ∈ D.X) (m' : exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ x ∈ D.X) {M : ℕ} (c : ConjugatePeriodLattice M γ.1 1) : γ ∈ D.norm_kronecker_eq_mul M :=
  Subgroup.subset_closure ⟨⟨fun a => mulVec_injective (funext fun b => projective_map_injective (by
      rw [← mulVec_mulVec, ← mulVec_mulVec, cast_mul_vec, ← bracket_eq_image_ad, ← bracket_eq_image_ad, cast_mul_vec, cast_mul_vec]
      exact H.exists_integral_commutator_expansion _ _)),
    Set.Subset.antisymm (Set.image_subset_iff.2 fun _ k => R.mul_vec_mem_of_preserves_relations H (lift_mul_inv_and_inv_mul γ).1 (mem_homogeneous_system_1 m) m' ((orbit_eq_of_mem m).ge k)) fun v k =>
      ⟨_, (orbit_eq_of_mem m).le (R.mul_vec_mem_substitution_relations H (lift_mul_inv_and_inv_mul γ).1 (mem_homogeneous_system_1 m) m' k), by rw [arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]⟩⟩, c⟩

theorem pullback_ring_congr (i : Fin D.n) : exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ exists_common_pullback_ring P i = exists_common_pullback_ring P' i := by rw [← integer_matrix_bound_mul, inv_mul_cancel_right]
theorem repr_change_basis_apply (v : complex_coordinate_condition D.n ℝ) (i : Fin D.n) : (exists_common_pullback_ring P').repr (exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ v) i = (exists_common_pullback_ring P).repr v i := by
  rw [repr_eq_inv_mul_vec, repr_eq_inv_mul_vec, mulVec_mulVec, ← lift_mul_eq_lift_add, inv_mul_cancel_left]

theorem basis_comparison_of_congruent_brackets (m : x ∈ D.X) (m' : x' ∈ D.X) (h1 : ∀ i j k, (exists_common_pullback_ring P').repr ⁅exists_common_pullback_ring P' i, exists_common_pullback_ring P' j⁆ k = (exists_common_pullback_ring P).repr ⁅exists_common_pullback_ring P i, exists_common_pullback_ring P j⁆ k)
    (h2 : ∀ i j, P'.1 i j % 3 = P.1 i j % 3)
    (h3 : 𝐐[D, x'] (exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ x - x') (exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ x - x') < 2 / 3) : P' * P⁻¹ ∈ D.norm_kronecker_eq_mul 3 := by
  have k : ∀ i j, exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹) *ᵥ ⁅exists_common_pullback_ring P i, exists_common_pullback_ring P j⁆ = ⁅exists_common_pullback_ring P' i, exists_common_pullback_ring P' j⁆ := fun i j =>
    (exists_common_pullback_ring P').ext_elem fun k => (repr_change_basis_apply _ k).trans (h1 i j k).symm
  have H : SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates ℝ (P' * P⁻¹)) := bounded_ratio_multiplier_of_joint_hypotheses fun u v => by
    rw [← (exists_common_pullback_ring P).sum_repr u, ← (exists_common_pullback_ring P).sum_repr v]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, mulVec_sum, mulVec_smul, k, pullback_ring_congr]
  refine exists_witness_of_equiv_pullbacks H m (mab_100 m' (H.homogeneous_system_of_integral_extension (lift_mul_inv_and_inv_mul _).1 (mem_homogeneous_system_1 m)) h3) fun p q => ?_
  rw [Units.val_mul, ← P.mul_inv, ← sub_mul, mul_apply]
  exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (Int.ModEq.dvd (h2 p k).symm) _

theorem exists_theta_addition_numerator {A ι : Type} [Fintype ι] (f : A → ι → ℝ) {N : ι → ℝ} (is_compatible_lie_extension : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) :
    ∃ s : Finset A, (s.card : ℝ) ≤ ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ s, ∀ i, |f a' i - f a i| < 1 := by
  classical
  rcases isEmpty_or_nonempty A with _ | _
  · exact ⟨∅, Nat.cast_zero.trans_le (Finset.prod_nonneg fun i _ => by linarith [is_compatible_lie_extension i]), fun a => isEmptyElim a⟩
  refine ⟨(Fintype.piFinset fun i => Finset.Icc (-(⌈N i⌉₊ : ℤ)) ⌈N i⌉₊).image (Function.invFun fun a i => ⌊f a i⌋),
    (Nat.cast_le.2 Finset.card_image_le).trans ?_, fun a => ⟨_, Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun i => ?_),
      fun i => Int.abs_sub_lt_one_of_floor_eq_floor (congrFun (Function.invFun_eq (f := fun a i => ⌊f a i⌋) ⟨a, rfl⟩) i)⟩⟩
  · rw [Fintype.card_piFinset, Nat.cast_prod]
    gcongr with i
    rw [Int.card_Icc, show ((⌈N i⌉₊ : ℤ) + 1 - -⌈N i⌉₊).toNat = 2 * ⌈N i⌉₊ + 1 by omega]
    push_cast
    linarith [Nat.ceil_lt_add_one (is_compatible_lie_extension i)]
  · have := abs_le.1 ((h a i).trans (Nat.le_ceil _))
    exact Finset.mem_Icc.2 ⟨Int.le_floor.2 (by exact_mod_cast this.1), by exact_mod_cast (Int.floor_le _).trans this.2⟩

theorem eq_of_integral_dist_lt_one {a b : ℝ} (p : ∃ m : ℤ, a = m) (q : ∃ m : ℤ, b = m) (h : |a - b| < 1) : a = b := by
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro p q
  have : |a - b| < 1 := by exact_mod_cast h
  rw [sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)]
theorem norm_bound_operator_action (t : 2 ≤ T) {r : ℝ} {i j : ℕ} (h : r ^ 2 ≤ T ^ i) (l : i ≤ j) : |r| ≤ T ^ j :=
  abs_le.2 (abs_le_of_sq_le_sq' (h.trans ((pow_le_restrict_scalars t (by omega)).trans_eq (pow_mul T j 2))) (by positivity))
theorem sq_le_pow_add_of_le_pow (t : 2 ≤ T) {r : ℝ} {i : ℕ} (z : 0 ≤ r) (h : r ≤ T ^ i) : r ^ 2 ≤ T ^ (i + i) := (pow_two r).trans_le (zero_free_polydisc_mul t h h z)
theorem shifted_power_le_power (t : 2 ≤ T) (i : ℕ) {k l : ℕ} (h : k ≤ l) : (2 * T ^ i + 3) ^ k ≤ T ^ ((i + 3) * l) := by
  have a : 1 ≤ T ^ i := one_le_pow₀ (by linarith)
  have b : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two t 3
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ T ^ (i + 3) by rw [pow_add]; nlinarith) k).trans ?_
  rw [← pow_mul]
  exact pow_le_restrict_scalars t (Nat.mul_le_mul_left _ h)

theorem quadratic_form_sub_le (m : x ∈ D.X) {A : ℝ} (exists_preimage_of_mem_degree_zero : 0 ≤ A) {R : Fin D.n → ℝ} (h : ∀ i, |R i * (exists_common_pullback_ring P).repr u i - R i * (exists_common_pullback_ring P).repr v i| < 1)
    (k : ∀ i, D.n ^ 2 * 𝐐[D, x] (exists_common_pullback_ring P i) (exists_common_pullback_ring P i) ≤ A * R i ^ 2) : 𝐐[D, x] (u - v) (u - v) ≤ A ∧ 𝐐[D, x] (v - u) (v - u) ≤ A := by
  refine (and_iff_left_of_imp fun a => ?_).2 ((conjugate_diagonal_quadratic_le m (P := P) (A := A / D.n ^ 2) fun i => ?_).trans ?_)
  · rwa [← neg_sub, ← neg_one_smul ℝ, approximate_quadratic_form_smul_diag, neg_one_sq, one_mul]
  · have := (sq_lt_one_iff_abs_lt_one _).2 (h i)
    rw [le_div_iff₀ (pow_pos (Nat.cast_pos.2 i.pos) 2), map_sub, Finsupp.sub_apply]
    nlinarith [mul_le_mul_of_nonneg_left (k i) (sq_nonneg ((exists_common_pullback_ring P).repr u i - (exists_common_pullback_ring P).repr v i)),
      mul_le_mul_of_nonneg_left this.le exists_preimage_of_mem_degree_zero]
  · by_cases z : (D.n : ℝ) ^ 2 = 0
    · rwa [z, zero_mul]
    · exact (mul_div_cancel₀ _ z).le

theorem matrix_action_bound.scalar_tower_polynomial_comparison (s : matrix_action_bound D x P T) (l : D.n ≤ n) {j : ℕ} (h : 𝐐[D, x] v v ≤ T ^ j) (i : Fin D.n) :
    (exists_common_pullback_ring P).repr v i ^ 2 ≤ T ^ (j + eval_product_coeff_relation n) := (U.scalar_tower_polynomial_comparison s.1 v i).trans (zero_free_polydisc_mul s.2.1 h ((s.exists_dual_coordinate_expansion l).2 i) ((matrix_reduction_of_auxiliary_bounds s.1).dot_mul_vec_nonneg_of_mem _))
theorem matrix_action_bound.tendsto_of_flat_valuation_transfer (s : matrix_action_bound D x P T) (i : Fin D.n) : 𝐐[D, x] (exists_common_pullback_ring P i) (exists_common_pullback_ring P i) ≤ T ^ 1 := (s.2.2 i).trans_eq (pow_one T).symm
theorem matrix_action_bound.field_range_le_of_ratios_generate (s : matrix_action_bound D x P T) (l : D.n ≤ n) (j : ℕ) (i : Fin D.n) : (T ^ j * (exists_common_pullback_ring P).repr x i) ^ 2 ≤ T ^ (j + j + (n + eval_product_coeff_relation n)) :=
  (mul_pow _ _ 2).trans_le (zero_free_polydisc_mul s.2.1 (sq_le_pow_add_of_le_pow s.2.1 (pow_nonneg (by linarith [s.2.1]) j) le_rfl)
    (s.scalar_tower_polynomial_comparison l ((quadratic_value_le_dimension (mem_homogeneous_system_1 s.1)).trans (nat_cast_le_pow_of_le l s.2.1)) i) (sq_nonneg _))
theorem o097893 (l : D.n ≤ n) (t : 2 ≤ T) {q : ℝ} (z : 0 ≤ q) (h : q ≤ T ^ 1) : D.n ^ 2 * q ≤ T ^ (n + n + 1) :=
  zero_free_polydisc_mul t (sq_le_pow_add_of_le_pow t (Nat.cast_nonneg _) (nat_cast_le_pow_of_le l t)) h z

def e2 (n : ℕ) : ℕ := (eval_product_coeff_relation n + 3 * n + 2 + 3) * (3 * (n * (n * n)))
theorem exists_multiple_of_eigenvalue_mem (l : D.n ≤ n) (t : 2 ≤ T) {A ι : Type} [Fintype ι] (x : A → complex_coordinate_condition D.n ℝ) (P : A → matrix_transformation_group D.n) (s : ∀ a, matrix_action_bound D (x a) (P a) T)
    (f : A → ι → ℝ) {N : ι → ℝ} (is_compatible_lie_extension : ∀ i, 0 ≤ N i) (h : ∀ a i, |f a i| ≤ N i) : ∃ S : Finset A,
      (S.card : ℝ) ≤ T ^ e2 n * ∏ i, (2 * N i + 3) ∧ ∀ a, ∃ a' ∈ S, P a' * (P a)⁻¹ ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ i, |f a' i - f a i| < 1 := by
  refine (exists_theta_addition_numerator (ι := (Fin 3 × Fin D.n × Fin D.n × Fin D.n) ⊕ ι) (fun a => Sum.elim (fun p =>
    ![(exists_common_pullback_ring (P a)).repr ⁅exists_common_pullback_ring (P a) p.2.1, exists_common_pullback_ring (P a) p.2.2.1⁆ p.2.2.2, ((P a).1 p.2.1 p.2.2.1 % 3 : ℤ),
      T ^ (n + 1) * (exists_common_pullback_ring (P a)).repr (x a) p.2.1] p.1) (f a)) (N := Sum.elim (fun _ => T ^ (eval_product_coeff_relation n + 3 * n + 2)) N)
    (Sum.forall.2 ⟨fun _ => pow_nonneg (by linarith) _, is_compatible_lie_extension⟩) fun a => Sum.forall.2 ⟨fun ⟨c, i, j, k⟩ => ?_, h a⟩).imp fun S =>
      And.imp (le_trans' ?_) (forall_imp fun a => Exists.imp fun a' => And.imp_right fun k => ⟨?_, fun i => k (.inr i)⟩)
  · have C := matrix_reduction_of_auxiliary_bounds (s a).1
    fin_cases c
    · exact norm_bound_operator_action t ((s a).scalar_tower_polynomial_comparison l ((C.power_series_lift_of_generators _ _).trans (zero_free_polydisc_mul t ((s a).tendsto_of_flat_valuation_transfer i) ((s a).tendsto_of_flat_valuation_transfer j) (C.dot_mul_vec_nonneg_of_mem _))) k) (by omega)
    · have : |(P a).1 i j % 3| ≤ 2 := abs_le.2 (by omega)
      exact le_trans (b := 2) (show |(((P a).1 i j % 3 : ℤ) : ℝ)| ≤ 2 by exact_mod_cast this)
        (t.trans (le_self_pow₀ (by linarith) (by omega)))
    · exact norm_bound_operator_action t ((s a).field_range_le_of_ratios_generate l _ i) (by omega)
  · rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (shifted_power_le_power t _ (by gcongr)) (Finset.prod_nonneg fun i _ => by linarith [is_compatible_lie_extension i])
  · refine basis_comparison_of_congruent_brackets (s a).1 (s a').1 (fun i j r => eq_of_integral_dist_lt_one (exists_integral_basis_coordinate (laurent_bracket_mem (coordinate_mem_field_1 i) (coordinate_mem_field_1 j)) r) (exists_integral_basis_coordinate (laurent_bracket_mem (coordinate_mem_field_1 i) (coordinate_mem_field_1 j)) r)
      (k (.inl (0, i, j, r)))) (fun i j => Int.cast_injective (eq_of_integral_dist_lt_one ⟨_, rfl⟩ ⟨_, rfl⟩ (k (.inl (1, i, j, j)))))
      ((quadratic_form_sub_le (s a').1 (P := P a') (A := 1 / 2) (by norm_num) (R := fun _ => T ^ (n + 1)) (fun i => ?_) fun i => ?_).2.trans_lt
        (by norm_num))
    · rw [repr_change_basis_apply]
      exact k (.inl (2, i, i, i))
    · have := o097893 l t ((matrix_reduction_of_auxiliary_bounds (s a').1).dot_mul_vec_nonneg_of_mem _) ((s a').tendsto_of_flat_valuation_transfer i)
      linarith [zero_free_polydisc_add t this this, show (T ^ (n + 1)) ^ 2 = T ^ (n + n + 1 + 1) by ring]

end finite_scale_index.polynomial_differentiation_condition_1.U
