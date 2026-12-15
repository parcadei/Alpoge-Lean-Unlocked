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
  obtain ⟨x, y, hxy⟩ := h.pow (m := e) (n := e)
  set m := linear_form_mul_matrix α β e
  set U : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.succ id
  set L : Matrix (Fin e) (Fin e) ℤ := m.submatrix Fin.castSucc id
  have hU : U.det = α ^ e := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U, m, linear_form_mul_matrix]
    · intro i j hij
      simp only [U, m, linear_form_mul_matrix, Matrix.submatrix_apply, id, Fin.val_succ]
      have : (j : ℕ) < i := hij
      split_ifs <;> omega
  have hL : L.det = β ^ e := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L, m, linear_form_mul_matrix]
    · intro i j hij
      simp only [L, m, linear_form_mul_matrix, Matrix.submatrix_apply, id, Fin.val_castSucc]
      have : (i : ℕ) < j := hij
      split_ifs <;> omega
  let polynomials_over_set : Matrix (Fin e) (Fin (e + 1)) ℤ := reindex_matrix ℤ Fin.succ
  let ValuationDegreeRules : Matrix (Fin e) (Fin (e + 1)) ℤ := reindex_matrix ℤ Fin.castSucc
  have h_loc_16544 : polynomials_over_set * m = U := row_selection_mul _ _
  have hPL : ValuationDegreeRules * m = L := row_selection_mul _ _
  refine ⟨(x • U.adjugate) * polynomials_over_set + (y • L.adjugate) * ValuationDegreeRules, ?_⟩
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, h_loc_16544, hPL, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.adjugate_mul, Matrix.adjugate_mul, hU, hL, smul_smul, smul_smul,
    ← add_smul, hxy, one_smul]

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
  have hx : (fun _ : Unit => arithmeticAction_1 M.W t x i) = ∑ j, t i j • fun _ : Unit => x j := by
    funext u
    simp [binary_map_apply_eq_sum]
  exact hx ▸ N.1.sum_mem fun j _ => h j

theorem mul_smul_mem_of_smul_mem {R : Type} [CommRing R] {M : int_102.{0} R} {N : M.Sub Unit} {a : R} {x : Unit → M.W}
    (h : a • x ∈ N.1) (b : R) : (a * b) • x ∈ N.1 := by
  rw [mul_comm, ← smul_smul]
  exact N.1.smul_mem b h

theorem smul_mem_map_scalar {R : Type} [CommRing R] {M : int_102.{0} R} {N : M.Sub Unit} {x : Unit → M.W} (h : x ∈ N.1) (a : R) :
    a • x ∈ (N.map (a • (1 : Matrix Unit Unit R))).1 :=
  ⟨x, h, by funext u; simp [binary_map_apply_eq_sum]⟩

variable {A : DenseRationalPlaceSystem} {k : ℕ} (E : IntegralUnimodularTuple A k) {p : ℤ × ℤ}

theorem rational_coordinate_eq_generator (v : Fin k) (p : ℤ × ℤ) : (E.u v p : ℚ) = E.polynomial_expression_bound_map_of_monomials v (eventually_bounded_family_relation_of_mem_adjoin p) := by
  simp [IntegralUnimodularTuple.u, weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, E.cast v, eventually_bounded_family_relation_of_mem_adjoin]

theorem coordinate_ne_zero_of_polynomial_criterion (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (v : Fin k) : E.u v p ≠ 0 := fun h =>
  hp.2 v (by rw [← rational_coordinate_eq_generator, h, Int.cast_zero])

theorem auxiliary_space_linear_form (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (j : ℕ) :
    local_bound_matrix_image (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) = prime_degree_bounds_map_cast_int_matrix (linear_form_mul_matrix p.2 (-p.1) j) (E.map_111 j) := by
  have hneg : E.uniform_polynomial_criterion (-(p.1 : ℚ), -(p.2 : ℚ)) := by
    refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
    · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
      simp [eventually_bounded_family_relation_of_mem_adjoin, Prod.ext_iff, h.1, h.2]
    · simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, eventually_bounded_family_relation_of_mem_adjoin] at h ⊢
      linear_combination -h
  have hm : cast_int_matrix ℚ (linear_form_mul_matrix p.2 (-p.1) j) = linear_form_mul_matrix (p.2 : ℚ) (-(p.1 : ℚ)) j := by
    rw [cast_linear_form_matrix, Int.cast_neg]
  rw [local_bound_matrix_image, prime_degree_bounds_map_cast_int_matrix, cast_binary_monomial_row, hm, binary_monomial_bound_of_ne_zero hp.1, ← weighted_atlas_transform.Data_1.pullback_degree_filtration_eq E.toData_1 hneg j,
      map_inf_preimage_eq, inf_comm]
  rfl

theorem filtration_step_of_comparison (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) (j : ℕ) :
    prime_degree_bounds_map_cast_int_matrix (binary_monomial_row p (j + 1)) (E.map_111 (j + 1)) = (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j) := by
  have hidx : E.exists_common_coordinate_indexing ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) = j + 1 := by
    have hc : ⌈((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
      exact_mod_cast Int.ceil_intCast ((E.arithmetic_compatibility_of_three_comparisons : ℤ) - j)
    simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, hc]
    omega
  rw [weighted_atlas_transform.Data_1.step_eq_map_binary_monomial E.toData_1 hp, hidx, prime_degree_bounds_map_cast_int_matrix, cast_binary_monomial_row]

theorem integral_filtration_at_infty (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) : is_bounded_integral_filtration (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) E.arithmetic_compatibility_of_three_comparisons :=
  weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hp ▸ weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 hp.1

theorem projection_weight_eq_sum_1 (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) : (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average :=
  weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hp ▸ weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 E.toData_1 hp.1

theorem sum_integer_interval_eq_range (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  symm
  refine Finset.sum_nbij' (fun j : ℕ => (R : ℤ) - j)
      (fun i : ℤ => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢
    omega
  · intro j _
    simp
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    push_cast
    rfl

theorem shifted_step_sum_eq {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) :
    ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) = R + y.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [← hy.projection_coloring_eq, A.mass, mul_one, add_comm]

theorem sum_triangular_eq_weighted_sum_1 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem valuation_square_difference_bound (hp : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p)) :
    ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (Fin_101.eta_100 (E.map_111 j) - j * Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j))) =
      isi_100 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2 := by
  have hl (j : ℕ) :
      Fin_101.eta_100 (E.map_111 j) = ∑ i ∈ Finset.range j, Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - i)) := by
    rw [weighted_atlas_transform.Data_1.finite_fiber_of_ne_zero E.toData_1 hp.1 j, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hp]
  have hn := (integral_filtration_at_infty E hp).norm_sq_eq_step_sum
  rw [A.mass, mul_one] at hn
  simp only [hl, Finset.sum_sub_distrib, sum_triangular_eq_weighted_sum_1]
  rw [hn, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    push_cast
    ring

theorem abs_projection_le_of_bounded {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ R := by
  have hs := shifted_step_sum_eq hy
  have hlo : 0 ≤ ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) :=
    Finset.sum_nonneg fun j _ => Fin_101.subspace_measure_nonneg_1 _
  have hhi :
      ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step (R - j)) ≤ ∑ j ∈ Finset.range (2 * R), (1 : ℝ) :=
    Finset.sum_le_sum fun j _ => (Fin_101.ratio_multiplier_mono le_top).trans_eq A.mass
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hhi
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

theorem size_le_of_bounded_filtration {y : A.M.F} {R : ℕ} (hy : is_bounded_integral_filtration y R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R := by
  have hw : y.BoundedFiltration R :=
    { low := fun a ha => top_le_iff.1 (hy.2.1.ge.trans (y.anti ha))
      high := fun a ha => by
        have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
        have h3 : (R : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast h2
        exact le_bot_iff.1 ((hy.1 a).le.trans ((y.anti h3).trans hy.2.2.le)) }
  exact (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass y).trans
      (hw.exists_uniform_weight_power_bound (Nat.cast_nonneg R) A.mass.le)

end PrimeMatrixConstructions
end Ari_102
