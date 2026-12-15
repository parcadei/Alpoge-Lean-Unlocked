module

public import P.GeneratedSublatticeOfWeightParity_M54562
public import P.PowUnit_M60539
import P.Core_M38654
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
open MetricCone
namespace PrimeMatrixConstructions
open DenseRationalPlaceSystem weighted_atlas_transform int_102.Sub

theorem exists_left_inverse_linear_form_matrix {α β : ℤ} (h : IsCoprime α β) (e : ℕ) :
    ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ, s * linear_form_mul_matrix α β e = 1 := by
  have low : ((linear_form_mul_matrix α β e).submatrix Fin.castSucc id).det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular _ fun i j hij => ?_]
    · simp [linear_form_mul_matrix]
    · have : (i : ℕ) < j := hij
      simp [linear_form_mul_matrix, this.ne, show (i : ℕ) ≠ j + 1 by omega]
  have high : ((linear_form_mul_matrix α β e).submatrix Fin.succ id).det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular fun i j hij => ?_]
    · simp [linear_form_mul_matrix]
    · have : (j : ℕ) < i := hij
      simp [linear_form_mul_matrix, this.ne', show (i : ℕ) + 1 ≠ j by omega]
  obtain ⟨a, b, hab⟩ := h.pow (m := e) (n := e)
  have exists_complementary_rank_minor : ∀ f : Fin e → Fin (e + 1), ∃ s : Matrix (Fin e) (Fin (e + 1)) ℤ,
      s * linear_form_mul_matrix α β e = ((linear_form_mul_matrix α β e).submatrix f id).det • (1 : Matrix (Fin e) (Fin e) ℤ) := fun f =>
    ⟨_, (Matrix.mul_assoc (Matrix.adjugate _) (reindex_matrix ℤ f) _).trans (by rw [row_selection_mul, Matrix.adjugate_mul])⟩
  obtain ⟨s, hs⟩ := exists_complementary_rank_minor Fin.succ
  obtain ⟨s', hs'⟩ := exists_complementary_rank_minor Fin.castSucc
  refine ⟨a • s + b • s', ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hs, hs', low, high, smul_smul, smul_smul, ← add_smul, hab,
    one_smul]

theorem symmetric_power_adjugate_mul {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (e : ℕ) :
    symmetric_power_matrix g.adjugate e * symmetric_power_matrix g e = 1 := by
  rw [← symmetric_power_matrix_mul, Matrix.mul_adjugate, hg, one_smul, symmetric_power_matrix_one]

theorem cast_binary_monomial_row (p : ℤ × ℤ) (e : ℕ) : cast_int_matrix ℚ (binary_monomial_row p e) = binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e :=
  map_binary_monomial_row (Int.castRingHom ℚ) p e

theorem cast_linear_form_matrix (α β : ℤ) (e : ℕ) : cast_int_matrix ℚ (linear_form_mul_matrix α β e) = linear_form_mul_matrix (α : ℚ) β e :=
  linear_form_map (Int.castRingHom ℚ) α β e

theorem cast_symmetric_power_matrix (g : Matrix (Fin 2) (Fin 2) ℤ) (e : ℕ) : cast_int_matrix ℚ (symmetric_power_matrix g e) = symmetric_power_matrix (cast_int_matrix ℚ g) e :=
  map_symmetric_power_matrix (Int.castRingHom ℚ) g e

theorem matrix_action_mem_of_maps_le {R : Type} [CommRing R] {M : int_102.{0} R} {ι κ : Type} [Fintype ι] {t : Matrix κ ι R} {x : ι → M.W}
    {N : M.Sub Unit} {i : κ} (h : ∀ j, (t i j • fun _ : Unit => x j) ∈ N.1) :
    (fun _ : Unit => arithmeticAction_1 M.W t x i) ∈ N.1 := by
  have sum : (fun _ : Unit => arithmeticAction_1 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext
    simp [binary_map_apply_eq_sum]
  exact sum ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : int_102.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, mul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_scalar {R : Type} [CommRing R] {M : int_102.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by rw [matrix_action_smul, one_matrix_action]⟩

variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem rational_coordinate_eq_generator (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.polynomial_expression_bound_map_of_monomials v (eventually_bounded_family_relation_of_mem_adjoin p) := by
  simp [IntegralUnimodularTuple.u, Data_1.polynomial_expression_bound_map_of_monomials, E.cast, cast_int_matrix, eventually_bounded_family_relation_of_mem_adjoin]

theorem coordinate_ne_zero_of_polynomial_criterion (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← rational_coordinate_eq_generator, h, Int.cast_zero])

theorem auxiliary_space_linear_form (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (j : ℕ) :
    local_bound_matrix_image (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) = prime_degree_bounds_map_cast_int_matrix (linear_form_mul_matrix p.2 (-p.1) j) (E.map_111 j) := by
  have off : E.uniform_polynomial_criterion (((-p.1 : ℤ) : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simpa [eventually_bounded_family_relation_of_mem_adjoin, Prod.ext_iff] using h
    · simp only [Data_1.polynomial_expression_bound_map_of_monomials, eventually_bounded_family_relation_of_mem_adjoin, Int.cast_neg] at h ⊢
      linarith
  rw [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast_binary_monomial_row, binary_monomial_bound_of_ne_zero hp.1, cast_linear_form_matrix, ← E.pullback_degree_filtration_eq off j, map_inf_preimage_eq, inf_comm,
    Int.cast_neg]
  rfl

theorem filtration_step_of_comparison (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (j : ℕ) :
    prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) = (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j) := by
  have idx : E.exists_common_coordinate_indexing (E.arithmetic_compatibility_of_three_comparisons - j) = j + 1 := by
    rw [Data_1.exists_common_coordinate_indexing, show (E.arithmetic_compatibility_of_three_comparisons - j : ℝ) = ((E.arithmetic_compatibility_of_three_comparisons - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [E.step_eq_map_binary_monomial hp, prime_degree_bounds_map_cast_int_matrix, cast_binary_monomial_row]
  exact congrArg (fun e => (E.map_111 e).map (binary_monomial_row (eventually_bounded_family_relation_of_mem_adjoin p) e)) idx.symm

theorem integral_filtration_at_infty (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) : is_bounded_integral_filtration (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1

theorem projection_weight_eq_sum_1 (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) : (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average :=
  E.fiber_value_eq_of_criterion hp ▸ E.projection_weight_eq_sum_1 hp.1

theorem sum_integer_interval_eq_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem shifted_step_sum_eq {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) :
    ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) = R + y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← hy.projection_coloring_eq, A.mass, mul_one, add_comm]

theorem sum_triangular_eq_weighted_sum_1 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem valuation_square_difference_bound (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))) =
      isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2 := by
  simp only [E.finite_fiber_of_ne_zero hp.1, E.fiber_value_eq_of_criterion hp]
  rw [(integral_filtration_at_infty E hp).norm_sq_eq_step_sum, A.mass, mul_one, add_sub_cancel_left, Finset.sum_sub_distrib, sum_triangular_eq_weighted_sum_1,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

theorem abs_projection_le_of_bounded {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ R := by
  have sum := shifted_step_sum_eq hy
  have low : 0 ≤ ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) :=
    Finset.sum_nonneg fun _ _ => Fin_101.subspace_measure_nonneg_1 _
  have high := Finset.sum_le_card_nsmul (Finset.range (2 * R)) (fun j => Fin_101.eta_100 (y.step (R - j))) 1
    fun _ _ => (Fin_101.ratio_multiplier_mono le_top).trans_eq A.mass
  rw [Finset.card_range, nsmul_one, Nat.cast_mul, Nat.cast_two] at high
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem size_le_of_bounded_filtration {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R := by
  have hy' := scale_radius_one_iff.2 hy
  have exists_computable_growth_exponent : y.BoundedFiltration R := ⟨fun _ ha => top_le_iff.1 (hy'.2.1 ▸ y.anti ha), hy'.2.2⟩
  have one : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  exact (Mri_100.size_le_of_bounded_filtration one y).trans (exists_computable_growth_exponent.exists_uniform_weight_power_bound R.cast_nonneg one.le)

end PrimeMatrixConstructions
end Ari_102
