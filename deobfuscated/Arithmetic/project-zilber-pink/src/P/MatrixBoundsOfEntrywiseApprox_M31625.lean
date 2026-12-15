import P.ExistsBoundedConjugateFields_M35171
import P.RationalBoxApproximation_M21107

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Finset
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (complex_linear_map_of_rational)
open indexed_polynomial_row (recursive_degree_bound_1 local_bracket_compatibility coordinate_lift_mul_vec map_aeval_eq_zero_of_ker_le)
open finitary_prime_condition (IntegralFieldRealization growth_subalgebra rational_transform_condition_1 admissible_polynomial_family_estimate exists_factorial_unit_threshold_of_std)
open finitary_prime_condition.Ab (lie_matrix_subgroup)
open A (recursive_bound_iff_norm_le norm_mul_vec_le_of_norm_le_one norm_add_le_of_ultrametric norm_sub_le_of_ultrametric exists_ball_differentiable_scaled_chart integral_automorphism_iff)
open level_subgroup (matrix_transform_complexity padic_norm_le_of_pow_dvd norm_and_inv_norm_le_one small_range_measure_transfer)
section
variable {n l : ℕ} [Fact l.Prime] {u x : rational_transform_condition_1 n l} {α β : growth_subalgebra n} {q M : ℕ}
variable (n l) in
def matrices_over_subring : Subgroup (rational_transform_condition_1 n l) := (exists_ball_differentiable_scaled_chart n l).toSubmonoid.units
theorem transfer_of_algebraic_independent_images : x ∈ matrices_over_subring n l ↔ ‖x.1‖ ≤ 1 ∧ ‖x⁻¹.1‖ ≤ 1 := Submonoid.mem_units_iff _ x
def rational_matrix_prime_condition (u : rational_transform_condition_1 n l) : Prop := ‖u.1‖ ≤ l ^ n ∧ ‖u⁻¹.1‖ ≤ l ^ n
theorem mab_100 (h : ‖x.1 - 1‖ < 1) : x ∈ matrices_over_subring n l := let ⟨_, a, b, c⟩ := square_corner_bounds_inv h; transfer_of_algebraic_independent_images.2 ⟨b, Units.inv_eq_of_mul_eq_one_right a ▸ c⟩
theorem norm_conjugate_le (h : rational_matrix_prime_condition u) {X : transform_compatible n ℚ_[l]} {r : ℝ} (e : ‖X‖ ≤ ‖(l : ℚ_[l])‖ ^ (2 * n) * r) : ‖u⁻¹.1 * X * u.1‖ ≤ r := by
  refine (norm_mul_le_of_le (norm_mul_le_of_le h.2 e) h.1).trans_eq ?_
  rw [Padic.norm_p, inv_pow, mul_right_comm, ← pow_add, ← two_mul, mul_inv_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero))]
theorem conjugate_mem_integral_matrices (h : rational_matrix_prime_condition u) (d : l ^ (2 * n + 1) ∣ M) (e : ‖x.1 - 1‖ ≤ ‖(M : ℚ_[l])‖) : u⁻¹ * x * u ∈ matrices_over_subring n l := mab_100 (by
  have := (norm_conjugate_le h ((e.trans (padic_norm_le_of_pow_dvd d)).trans_eq (pow_succ _ _))).trans_lt intertwine_and_conjugate_hom
  rwa [mul_sub, sub_mul, mul_one, Units.inv_mul] at this)
theorem derivation_bound_of_galois {y : rational_transform_condition_1 n l} (h : x ∈ matrices_over_subring n l) {r : ℝ} (e : ‖(x * y).1‖ ≤ r) : ‖y.1‖ ≤ r := by simpa using (padic_value_prime_zpow (transfer_of_algebraic_independent_images.1 h).2 _).trans e
theorem norm_le_of_mul_right_le {y : rational_transform_condition_1 n l} (h : x ∈ matrices_over_subring n l) {r : ℝ} (e : ‖(y * x).1‖ ≤ r) : ‖y.1‖ ≤ r := by
  have := (galois_valuation_estimate (transfer_of_algebraic_independent_images.1 h).2 _).trans e
  rwa [← Units.val_mul, mul_inv_cancel_right] at this
theorem padic_norm_nat_smul (c : ℕ) (X : transform_compatible n ℚ) : ‖(complex_linear_map_of_rational ((c : ℚ) • X) : transform_compatible n ℚ_[l])‖ = ‖(c : ℚ_[l])‖ * ‖(complex_linear_map_of_rational X : transform_compatible n ℚ_[l])‖ := by
  rw [← norm_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact congrArg _ (map_nsmul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _)
theorem map_rational_conjugation (α : growth_subalgebra n) (X : transform_compatible n ℚ) : complex_linear_map_of_rational (α⁻¹.1 * X * α.1) = (admissible_polynomial_family_estimate l α)⁻¹.1 * complex_linear_map_of_rational X * (admissible_polynomial_family_estimate l α).1 :=
  (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) (α⁻¹.1 * X) α.1).trans (congrArg (· * (admissible_polynomial_family_estimate l α).1) (map_mul (intermediate_field_of_polynomial_hypotheses ℚ_[l]) α⁻¹.1 X))
theorem quadratic_forms_eq_sum_embeddings {A : transform_compatible n ℤ} (e : (q : ℚ) • (α.1 - 1) = (M : ℚ) • pairing_condition_of_abs_det_le A) (d : ¬ l ∣ q) : ‖(admissible_polynomial_family_estimate l α).1 - 1‖ ≤ ‖(M : ℚ_[l])‖ := by
  have := padic_norm_nat_smul (l := l) q (α.1 - 1)
  rw [e, padic_norm_nat_smul, level_subgroup.valuation_eq_one_of_not_dvd_2 d, one_mul] at this
  rw [show (admissible_polynomial_family_estimate l α).1 - 1 = complex_linear_map_of_rational (α.1 - 1) from ((map_sub (intermediate_field_of_polynomial_hypotheses ℚ_[l]) _ _).trans (congrArg _ (map_one _))).symm, ← this]
  exact mul_le_of_le_one_right (norm_nonneg _) (matrix_transform_complexity A)
theorem mem_subring_matrices_of_not_dvd (h : polynomial_ideal_point_set_condition q α.1) (d : ¬ l ∣ q) : admissible_polynomial_family_estimate l α ∈ matrices_over_subring n l := by
  obtain ⟨-, -, A, B, a, b⟩ := h
  have a' := matrix_transform_complexity (l := l) A
  have b' := matrix_transform_complexity (l := l) B
  rw [← coe_units_inv] at b
  simp only [a, b, padic_norm_nat_smul, level_subgroup.valuation_eq_one_of_not_dvd_2 d, one_mul] at a' b'
  exact transfer_of_algebraic_independent_images.2 ⟨a', b'⟩
theorem ideal_point_mul_left_right (h : polynomial_ideal_point_set_condition q α.1) (h' : polynomial_ideal_point_set_condition M β.1) : polynomial_ideal_point_set_condition (q * M) (α * β).1 := by
  obtain ⟨p, -, A, B, a, b⟩ := h
  obtain ⟨p', -, A', B', a', b'⟩ := h'
  have z : ∀ A B : transform_compatible n ℤ, pairing_condition_of_abs_det_le (A * B) = pairing_condition_of_abs_det_le A * pairing_condition_of_abs_det_le B := map_mul (local_parameter ℚ)
  exact ⟨Nat.mul_pos p p', (α * β).det_ne_zero, A * A', B' * B, by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul],
    by rw [z, b, b', smul_mul_smul_comm, Nat.cast_mul, Units.val_mul, Matrix.mul_inv_rev, mul_comm]⟩
theorem exists_integer_matrix_of_padic_bounds {X : transform_compatible n ℚ} (h : ∀ l : IntegralFieldRealization, ‖(complex_linear_map_of_rational X : transform_compatible n ℚ_[l])‖ ≤ 1) : ∃ A, pairing_condition_of_abs_det_le A = X :=
  ⟨of fun i j => (X i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun p a =>
    haveI := Fact.mk a; a.coprime_iff_not_dvd.1 (finitary_prime_condition.MatrixAction.den_coprime_of_mem_valuation_ring ((padic_inv_norm_le_of_dvd zero_le_one).1 (h ⟨p, a⟩) i j)))⟩
theorem tensor_coordinate_mul_vec_1 {p : ℕ} {w : ℕ → matrix_transformation_group n} {W W' : transform_compatible n ℚ_[l]} (h : EventuallyRingHom p w W) (h' : EventuallyRingHom p w W') (pp : p.Prime) (projection_eq_of_bracket_eq_zero : 3 < p) (ne : l ≠ p) : W = W' :=
  eq_of_forall_dist_le fun ε e => by
    obtain ⟨j, hj⟩ := (aeval_map_subring (l := l) 1 e).exists
    have lv := level_subgroup.arithmetic_family_of_base pp projection_eq_of_bracket_eq_zero fun d : p ∣ l ^ j => ne ((Nat.prime_dvd_prime_iff_eq pp Fact.out).1 (pp.dvd_of_dvd_pow d)).symm
    rw [dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (complex_linear_map_of_rational (pairing_condition_of_abs_det_le (w (3 * l ^ j)).1))]
    exact ((norm_sub_le_of_ultrametric ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (h _ lv)) ((recursive_bound_iff_norm_le (norm_nonneg _)).1 (h' _ lv))).trans (padic_norm_le_of_pow_dvd (dvd_mul_left _ _))).trans
      (by rw [mul_one] at hj; exact hj.le)
end
theorem eventually_distance_bound_of_rationality {l : IntegralFieldRealization} {T : Finset IntegralFieldRealization} (h : l ∉ T) (k : ℕ) : (∏ a ∈ T, a.1 ^ k).Coprime l :=
  Nat.Coprime.prod_left fun a m => ((Nat.coprime_primes a.2 l.2).2 fun e => h (Subtype.ext e ▸ m)).pow_left k
variable {n : ℕ} (𝒢 : Submonoid (growth_subalgebra n)) (u : ∀ l : IntegralFieldRealization, rational_transform_condition_1 n l) (T : Finset IntegralFieldRealization)
theorem flat_bound_of_surjective_tests (h : ∀ l ∈ T, rational_matrix_prime_condition (u l) ∧ ∀ M : ℕ, 0 < M → M.Coprime l → ∃ α ∈ 𝒢, (u l)⁻¹ * admissible_polynomial_family_estimate l α ∈ matrices_over_subring n l ∧
      ∀ l' : IntegralFieldRealization, l' ≠ l → admissible_polynomial_family_estimate l' α ∈ matrices_over_subring n l' ∧ ‖(admissible_polynomial_family_estimate l' α).1 - 1‖ ≤ ‖(M : ℚ_[l'])‖) :
    ∃ g ∈ 𝒢, ∀ l, (l ∈ T → (u l)⁻¹ * admissible_polynomial_family_estimate l g ∈ matrices_over_subring n l) ∧ (l ∉ T → admissible_polynomial_family_estimate l g ∈ matrices_over_subring n l) := by
  induction T using Finset.cons_induction with
  | empty => exact ⟨1, one_mem _, fun l => ⟨by simp, fun _ => by rw [map_one]; exact one_mem _⟩⟩
  | cons l T m i =>
    obtain ⟨g, g1, g2⟩ := i fun a b => h a (mem_cons_of_mem b)
    obtain ⟨α, a1, a2, a3⟩ := (h l (mem_cons_self _ _)).2 _ (prod_pos fun a _ => pow_pos a.2.pos _) (eventually_distance_bound_of_rationality m (2 * n + 1))
    refine ⟨α * g, mul_mem a1 g1, fun a => ⟨fun b => ?_, fun b => ?_⟩⟩ <;> rw [map_mul]
    · rcases mem_cons.1 b with rfl | c
      · rw [← mul_assoc]; exact mul_mem a2 ((g2 a).2 m)
      · simpa [mul_assoc] using mul_mem (conjugate_mem_integral_matrices (h a b).1 (dvd_prod_of_mem (fun a : IntegralFieldRealization => a.1 ^ (2 * n + 1)) c) (a3 a fun e => m (e ▸ c)).2) ((g2 a).1 c)
    · rw [mem_cons, not_or] at b
      exact mul_mem (a3 a b.1).1 ((g2 a).2 b.2)
theorem homogeneous_mem_span_of_degree_gt (h : ∀ l ∈ T, ∃ s ∈ 𝒢, ¬ ‖((u l)⁻¹ * admissible_polynomial_family_estimate l s * u l).1‖ ≤ 1 ∧ ∀ a ∈ T, a ≠ l → (u a)⁻¹ * admissible_polynomial_family_estimate a s * u a ∈ matrices_over_subring n a) (J : Finset IntegralFieldRealization) :
    J ⊆ T → ∃ t ∈ 𝒢, ∀ l ∈ T, (l ∉ J → (u l)⁻¹ * admissible_polynomial_family_estimate l t * u l ∈ matrices_over_subring n l) ∧ (l ∈ J → ¬ ‖((u l)⁻¹ * admissible_polynomial_family_estimate l t * u l).1‖ ≤ 1) := by
  induction J using Finset.cons_induction with
  | empty => exact fun _ => ⟨1, one_mem _, fun l _ => ⟨by simp, by simp⟩⟩
  | cons l J m i =>
    intro e
    obtain ⟨t, t1, t2⟩ := i ((subset_cons m).trans e)
    obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := h l (e (mem_cons_self _ _))
    refine ⟨s * t, mul_mem s1 t1, fun a b => ?_⟩
    rw [show (u a)⁻¹ * admissible_polynomial_family_estimate a (s * t) * u a = (u a)⁻¹ * admissible_polynomial_family_estimate a s * u a * ((u a)⁻¹ * admissible_polynomial_family_estimate a t * u a) by simp [mul_assoc], mem_cons, not_or]
    refine ⟨fun c => mul_mem (mul_vec_eq_zero_of_det_ne_zero a b c.1) ((t2 a b).1 c.2), ?_⟩
    rintro (rfl | c) k
    · exact s2 (norm_le_of_mul_right_le ((t2 a b).1 m) k)
    · exact (t2 a b).2 c (derivation_bound_of_galois (mul_vec_eq_zero_of_det_ne_zero a b fun e => m (e ▸ c)) k)
end finite_scale_index.integral_polynomial_hypothesis.fin_orthonormal_basis
