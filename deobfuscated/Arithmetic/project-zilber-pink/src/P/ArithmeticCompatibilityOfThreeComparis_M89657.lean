module

public import P.OneLeHeight_M51952
public import P.PrimeIdealExtensionStep_M57646
public import P.ExistsEqOfMixedMoments_M78848

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open MetricCone DenseRationalPlaceSystem Matrix
variable {A : DenseRationalPlaceSystem}

theorem exists_unimodular_tuple_preserving_column {k : ℕ} (E : weighted_atlas_transform.Data_1 A.M k) (fin : ∀ v, A.type_a_weight_parity_condition (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (exists_complementary_rank_minor : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegralUnimodularTuple A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose s t hst using prim
  let exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -t v, s v]
  have one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := fun v => by
    rw [Matrix.det_fin_two_of]; linear_combination hst v
  have row : ∀ v j, cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 j = E.g v 0 j := fun v j => by
    rw [exists_complementary_rank_minor v]; fin_cases j <;> rfl
  have dif_105 : ∀ v, (cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)).det ≠ 0 := fun v => by
    rw [cast_int_matrix, ← Int.cast_det, one]; simp
  refine ⟨⟨⟨fun v => cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v), dif_105, fun v w hvw => by simpa only [row] using E.exists_uniform_weight_relation hvw,
    E.z, E.R, E.int⟩, exists_factorial_unit_threshold_of_std, fun _ => rfl, one, fin, _, fun v =>
      Finset.le_sup (f := fun v => valued_linear_size (exists_factorial_unit_threshold_of_std v)) (Finset.mem_univ v)⟩,
    fun v => funext (row v), rfl, rfl, fun v p => by simp [IntegralUnimodularTuple.u, exists_factorial_unit_threshold_of_std]⟩

structure CoprimeSumHypotheses (a b c : ℕ) (E : weighted_atlas_transform.Data_1 A.M 4) (R₀ R₁ : ℕ) (ν : LocalDivisorSpaces A) : Prop where
  a_pos : 1 ≤ a
  le : a ≤ b
  add : a + b = c
  eventually_distance_bound_of_rationality : Nat.Coprime a b
  one_le_inner_radius : 1 ≤ R₀
  one_le_outer_radius : 1 ≤ R₁
  fin : ∀ v, A.type_a_weight_parity_condition (E.z v)
  range : E.R = ![R₀, R₀, R₀, R₁]
  exists_complementary_rank_minor : (fun v => E.g v 0) = ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]]
  off : ∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)

namespace CoprimeSumHypotheses
variable {a b c : ℕ} {E : weighted_atlas_transform.Data_1 A.M 4} {R₀ R₁ : ℕ} {ν : LocalDivisorSpaces A} (h : CoprimeSumHypotheses a b c E R₀ R₁ ν)
include h

theorem arithmetic_compatibility_of_three_comparisons : E.arithmetic_compatibility_of_three_comparisons = 3 * R₀ + R₁ := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.range, Fin.sum_univ_four]; omega

theorem modular_entry_ne_zero : a ≠ 0 := by have := h.a_pos; omega

theorem quadratic_expression_ne_zero : b ≠ 0 := by have := h.a_pos; have := h.le; omega

theorem map_c_four_cube_ne_c_six_sq : c ≠ 0 := by have := h.a_pos; have := h.add; omega

theorem coprime_outer_terms : Nat.Coprime a c := by
  rw [← h.add, Nat.coprime_self_add_right]; exact h.eventually_distance_bound_of_rationality

theorem coprime_components : Nat.Coprime b c := by
  rw [← h.add, Nat.coprime_add_self_right]; exact h.eventually_distance_bound_of_rationality.symm

theorem bounded_integral_filtration_at_three : weighted_atlas_transform.is_bounded_integral_filtration (E.z 3) R₁ := by simpa [h.range] using E.int 3

theorem int (v : Fin 3) : weighted_atlas_transform.is_bounded_integral_filtration (E.z v.castSucc) R₀ := by
  have wed_100 := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using wed_100

theorem ideal_sheaf_local_coordinate_form {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_mem_1062 : u ≠ 0) :
    Disjoint (finite_place_sum_bound u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ hℓ hν => h.off ℓ hν (((mem_bad_places_iff h_mem_1062).1 hℓ).trans hu)

theorem uniform_criterion_one_neg_one_1 : E.uniform_polynomial_criterion (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have hc : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.map_c_four_cube_ne_c_six_sq
  rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, congrFun h.exists_complementary_rank_minor v]
  fin_cases v <;> simp; linarith

theorem exists_field_extension_of_integral (d : SubspaceDegree A) {C : ℝ} (hC : d.prime_measure_hypothesis_1 C) :
    d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) +
        Real.log c * ((E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average)) ≤
      -d.local_divisor_weight ν (E.exi_113 (1, -1)) + Real.log c * isi_100 (E.z 3).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (1, -1)).exists_maximal_ideal_of_valuation +
        Real.log 2 * (R₁ * E.arithmetic_compatibility_of_three_comparisons) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero h.map_c_four_cube_ne_c_six_sq
  have hu0 : a + c ≠ 0 := by have := h.map_c_four_cube_ne_c_six_sq; omega
  obtain ⟨E', hg, hz, hR, hu⟩ :=
    exists_unimodular_tuple_preserving_column E h.fin ![(1, 0), (-1, 1), (0, 1), ((c : ℤ), -(a : ℤ))]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_outer_terms.symm).neg_right])
    (fun v => by rw [congrFun h.exists_complementary_rank_minor v]; fin_cases v <;> simp)
  have hoff := h.uniform_criterion_one_neg_one_1
  obtain ⟨h_loc_8203, hlo_133⟩ := fiber_unchanged_under_extension (D' := E'.toData_1) hg hz hR hoff
  have h_loc_17889 := degree_filtration_congr (D' := E'.toData_1) hg hz hR (2 * E.arithmetic_compatibility_of_three_comparisons)
  have h_loc_4634 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by simp only [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have hq : eventually_bounded_family_relation_of_mem_adjoin (1, -1) = (1, -1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have h_loc_19600 : ht ((1 : ℤ), (-1 : ℤ)) = 0 := by simp [ht]
  let P : Fin 4 → Finset Nat.Primes := ![∅, ∅, ∅, finite_place_sum_bound (a + c)]
  have h_loc_7251 : Pairwise fun v w => Disjoint (P v) (P w) := by
    intro v w hvw
    fin_cases v <;> fin_cases w <;> simp [P] at hvw ⊢
  have hdisj : ∀ v, Disjoint (P v) ν.supp := by
    intro v
    fin_cases v <;> first
      | exact Finset.disjoint_empty_left _
      | exact h.ideal_sheaf_local_coordinate_form (dvd_mul_left _ _) hu0
  have key := (hC E' (1, -1) ν P isCoprime_one_left (by rw [hq]; exact h_loc_8203) h_loc_7251 hdisj).1
  rw [hq, hlo_133, h_loc_4634, h_loc_17889, hz, hR, h_loc_19600, zero_mul, add_zero] at key
  set y := E.exi_113 ((1 : ℚ), (-1 : ℚ)) with hy
  have hu3 : E'.u 3 (1, -1) = ((a + c : ℕ) : ℤ) := by rw [hu]; simp; omega
  have h_loc_21996 : E.R 3 = R₁ := by rw [h.range]; rfl
  have h_le_1556 : ∀ u, finite_prime_weight_1 ∅ u = 0 := fun _ => Finset.sum_empty
  have h_loc_13387 : finite_prime_weight_1 (finite_place_sum_bound (a + c)) ((a + c : ℕ) : ℤ) = Real.log (a + c : ℕ) := by
    simp only [finite_prime_weight_1, ← sum_log_prime_mul_valuation_eq_log hu0, mul_comm]
  simp only [Fin.sum_univ_four, P, Matrix.cons_val, hu3, h_loc_13387, h_loc_21996, h_le_1556, Finset.sum_empty,
    mul_zero, zero_add, ← interval_endpoint_difference_bound hu0] at key
  have h_loc_2761 : weighted_atlas_transform.is_bounded_integral_filtration y E.arithmetic_compatibility_of_three_comparisons := by rw [hy, ← E.fiber_value_eq_of_criterion hoff]; exact E.integral_filtration_at_infty hoff.1
  have h_le_2940 : y.mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := by
    rw [hy, ← E.fiber_value_eq_of_criterion hoff]; exact E.projection_weight_eq_sum_1 hoff.1
  have hP : 0 ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + y.mul_volume_ball_le_lintegral_of_circle_average) * ((R₁ : ℝ) - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_projection_le_of_bounded h_loc_2761)).1])
      (by linarith [(abs_le.1 (abs_projection_le_of_bounded h.bounded_integral_filtration_at_three)).2])
  have hG := (abs_le.1 (abs_weighted_bound_le_log (Int.natCast_ne_zero.2 hu0) y (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at hG
  have hN : 0 ≤ isi_100 (E.z 3).exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation := mul_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)
  have coefficient_norm_4 : Real.log c ≤ Real.log (a + c : ℕ) :=
    Real.log_le_log hc (by exact_mod_cast (show c ≤ a + c by omega))
  have hL2 : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by positivity) ?_
    have := h.le; have := h.add
    exact_mod_cast (show a + c ≤ 2 * c by omega)
  rw [← h_le_2940]
  linarith [mul_le_mul_of_nonneg_right coefficient_norm_4 hP, mul_le_mul_of_nonneg_right hL2 hN,
    mul_le_mul_of_nonneg_left (mul_le_mul (size_le_of_bounded_filtration h.bounded_integral_filtration_at_three) (size_le_of_bounded_filtration h_loc_2761) (matrix_norm_nonneg _)
      (Nat.cast_nonneg _)) (Real.log_nonneg one_le_two)]

end CoprimeSumHypotheses
end IntegralMatrices
end Ari_102
