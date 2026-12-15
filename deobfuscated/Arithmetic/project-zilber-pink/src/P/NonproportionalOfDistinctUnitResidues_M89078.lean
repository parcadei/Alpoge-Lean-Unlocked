import P.ExistsUniformIntegralSpanBound_M83926
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.AffineHeightLeOfPullbackVanishes_M96787

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.PolynomialGrowth.PeriodLatticeBounds
open finite_scale_index Matrix Filter PolynomialMethods.K finite_scale_index.fib_100.MatrixNorm_1
def rational_matrix_point_condition (D : IsHypersurfacePresentation) (u : ℝ) : Prop := (∀ i, |D.y₀ i| ≤ u) ∧ ∀ x ∈ D.X, ∀ e : complex_coordinate_condition D.n ℝ, (∀ i, |e i| ≤ 1) →
  0 ≤ -((u • D.y₀ + e) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x) ∧ ∀ i, |x i| ≤ -((u • D.y₀ + e) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x)
theorem nonproportional_of_distinct_unit_residues (D : IsHypersurfacePresentation) : ∀ᶠ u in atTop, rational_matrix_point_condition D u := by
  obtain ⟨C, C0, h⟩ := exists_norm_bound_of_neg_pairing D.mem
  obtain ⟨K, K0, k⟩ := exists_pos_mul_vec_norm_bound (scaled_mul_mem_filtration D.L ℝ)
  filter_upwards [eventually_ge_atTop ‖D.y₀‖, eventually_ge_atTop ((D.n * K + 1) * C)] with u a b
  refine ⟨fun i => (norm_le_pi_norm D.y₀ i).trans a, fun x m e l => ?_⟩
  have c : e ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x ≤ D.n * (K * ‖x‖) :=
    (Finset.sum_le_card_nsmul Finset.univ (fun i => e i * (scaled_mul_mem_filtration D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (l i)).trans ((norm_le_pi_norm (scaled_mul_mem_filtration D.L ℝ *ᵥ x) i).trans (k x)))).trans_eq
      (by rw [Finset.card_fin, nsmul_eq_mul])
  have h1 := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right b (nonneg_of_mul_nonneg_right ((norm_nonneg x).trans (h x m)) C0)
  have : ‖x‖ ≤ -((u • D.y₀ + e) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x) := by
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    linarith
  exact ⟨(norm_nonneg x).trans this, fun i => (norm_le_pi_norm x i).trans this⟩
theorem rational_point_differential_algebra {D : IsHypersurfacePresentation} {R : ℕ} (h : HeightGrowthBounds D R) : PointedDifferentialAlgebra (A 150 R) (rational_matrix_point_condition D) := by
  have := box_parametrization_principle.local_height_condition_holds_3.coordinate_row_pairing h.1
  have : DomainScaleBound (coordinate_row_pairing h.1) D 0 := ⟨h⟩
  unfold rational_matrix_point_condition
  exact unary_relation_complexity_bound (coordinate_row_pairing h.1) 150
theorem arithmetic_prime_matrix_bound {D : IsHypersurfacePresentation} {R b : ℕ} (h : HeightGrowthBounds D R) (l : A 153 R ≤ b) : ArithmeticLinearRelations.prime_matrix_lifting_condition D b := by
  obtain ⟨a, c⟩ := (box_parametrization_principle.difference_eq_sum_self_pairings _ (NumberFieldPolynomials_5.exi_138 h.1)).1 _ (rational_point_differential_algebra h) (nonproportional_of_distinct_unit_residues D).frequently _ le_rfl
  have u : A 1 (A 150 R) * A 1 (A 150 R) + 1 ≤ b :=
    (NumberFieldPolynomials_5.ad h.1 (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter h.1 NumberFieldPolynomials_5.iterate_bound_add.le NumberFieldPolynomials_5.iterate_bound_add.le) (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations h.1 (by decide))).trans l
  generalize A 1 (A 150 R) = N at a c u
  have e : ∀ i, |(round (N * D.y₀ i) : ℝ) - N * D.y₀ i| ≤ 1 := fun i => (abs_sub_comm _ _).trans_le ((abs_sub_round _).trans (by norm_num))
  refine ⟨fun i => round (N * D.y₀ i), fun i => ?_, fun x m => ?_⟩
  · have v := abs_add_le (N * D.y₀ i) ((round (N * D.y₀ i) : ℝ) - N * D.y₀ i)
    rw [add_sub_cancel, abs_mul, Nat.abs_cast] at v
    have w : |(round (N * D.y₀ i) : ℝ)| ≤ b :=
      (v.trans (add_le_add (mul_le_mul_of_nonneg_left (a i) N.cast_nonneg) (e i))).trans (by exact_mod_cast u)
    exact_mod_cast w
  · have v := c x m _ e
    rw [show ((N : ℝ) • D.y₀ + fun i => (round (N * D.y₀ i) : ℝ) - N * D.y₀ i) = cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun i => round (N * D.y₀ i)) from
      funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at v
    exact (pi_norm_le_iff_of_nonneg v.1).2 v.2
theorem finite_matrix_condition_holds_1 : prime_matrix_data_of_graded_generators := fun _ g _ _ R _ h l => arithmetic_prime_matrix_bound h ((generated_subring_le g (n := 99) (by omega) R).trans l)
end PolynomialMethods.PolynomialGrowth.PeriodLatticeBounds
