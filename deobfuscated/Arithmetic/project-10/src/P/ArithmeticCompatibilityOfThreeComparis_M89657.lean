module

public import P.OneLeHeight_M51952
public import P.PrimeIdealExtensionStep_M57646
public import P.ExistsEqOfMixedMoments_M78848

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open MetricCone DenseRationalPlaceSystem Matrix
variable {A : DenseRationalPlaceSystem}

theorem exists_unimodular_tuple_preserving_column {k : ℕ} (E : weighted_atlas_transform.Data_1 A.M k) (fin : ∀ v, A.type_a_weight_parity_condition (E.z v)) (l : Fin k → ℤ × ℤ)
    (prim : ∀ v, IsCoprime (l v).1 (l v).2) (exists_complementary_rank_minor : ∀ v, E.g v 0 = ![((l v).1 : ℚ), (l v).2]) :
    ∃ E' : IntegralUnimodularTuple A k, (∀ v, E'.g v 0 = E.g v 0) ∧ E'.z = E.z ∧ E'.R = E.R ∧
      ∀ v p, E'.u v p = (l v).1 * p.1 + (l v).2 * p.2 := by
  choose x y h using prim
  let exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => !![(l v).1, (l v).2; -y v, x v]
  have one : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := fun v => by
    rw [det_fin_two_of, ← h v]
    ring
  have first : ∀ v, cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 = E.g v 0 := fun v => by
    rw [exists_complementary_rank_minor]
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨⟨fun v => cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v), fun v => ?_, fun v w h => ?_, E.z, E.R, E.int⟩, exists_factorial_unit_threshold_of_std, fun _ => rfl, one, fin,
    Finset.univ.sup fun v => valued_linear_size (exists_factorial_unit_threshold_of_std v), fun v => Finset.le_sup (f := fun v => valued_linear_size (exists_factorial_unit_threshold_of_std v))
      (Finset.mem_univ v)⟩, first, rfl, rfl, fun _ _ => rfl⟩
  · rw [cast_int_matrix, ← Int.cast_det, one]
    simp
  · simpa only [first] using E.exists_uniform_weight_relation h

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
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h.range, Fin.sum_univ_four]
  ring
theorem modular_entry_ne_zero : a ≠ 0 := by have := h.a_pos; omega
theorem quadratic_expression_ne_zero : b ≠ 0 := by have := h.a_pos; have := h.le; omega
theorem map_c_four_cube_ne_c_six_sq : c ≠ 0 := by have := h.a_pos; have := h.add; omega
theorem coprime_outer_terms : Nat.Coprime a c := by rw [← h.add]; simpa using h.eventually_distance_bound_of_rationality
theorem coprime_components : Nat.Coprime b c := by rw [← h.add]; simpa using h.eventually_distance_bound_of_rationality.symm
theorem bounded_integral_filtration_at_three : weighted_atlas_transform.is_bounded_integral_filtration (E.z 3) R₁ := by simpa [h.range] using E.int 3
theorem int (v : Fin 3) : weighted_atlas_transform.is_bounded_integral_filtration (E.z v.castSucc) R₀ := by
  have := E.int v.castSucc
  fin_cases v <;> simpa [h.range] using this
theorem ideal_sheaf_local_coordinate_form {u : ℕ} (hu : u ∣ a * b * c * (a + c)) (h_mem_1062 : u ≠ 0) : Disjoint (finite_place_sum_bound u) ν.supp :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ => h.off ℓ h₂ (((mem_bad_places_iff h_mem_1062).1 h₁).trans hu)

theorem uniform_criterion_one_neg_one_1 : E.uniform_polynomial_criterion (1, -1) := by
  refine ⟨by simp, fun v => ?_⟩
  have : (c : ℚ) + a ≠ 0 := by have := h.a_pos; positivity
  rw [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, congrFun h.exists_complementary_rank_minor v]
  fin_cases v <;> simp [this]

theorem exists_field_extension_of_integral (d : SubspaceDegree A) {C : ℝ} (hC : d.prime_measure_hypothesis_1 C) :
    d.local_divisor_weight_1 ν (E.map_111 (2 * E.arithmetic_compatibility_of_three_comparisons)) + Real.log c * ((E.arithmetic_compatibility_of_three_comparisons + ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average)) ≤
      -d.local_divisor_weight ν (E.exi_113 (1, -1)) + Real.log c * isi_100 (E.z 3).exists_maximal_ideal_of_valuation * isi_100 (E.exi_113 (1, -1)).exists_maximal_ideal_of_valuation +
        Real.log 2 * (R₁ * E.arithmetic_compatibility_of_three_comparisons) + C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) := by
  obtain ⟨E', hg, hz, hR, hu⟩ := exists_unimodular_tuple_preserving_column E h.fin ![(1, 0), (-1, 1), (0, 1), (c, -a)]
    (fun v => by
      fin_cases v
      exacts [isCoprime_one_left, isCoprime_one_right, isCoprime_one_right,
        (Nat.isCoprime_iff_coprime.2 h.coprime_outer_terms.symm).neg_right])
    (fun v => by rw [congrFun h.exists_complementary_rank_minor v]; fin_cases v <;> simp)
  have pt : eventually_bounded_family_relation_of_mem_adjoin (1, -1) = (1, -1) := by simp [eventually_bounded_family_relation_of_mem_adjoin]
  have hac : a + c ≠ 0 := by have := h.a_pos; omega
  obtain ⟨off, fib⟩ := fiber_unchanged_under_extension hg hz hR h.uniform_criterion_one_neg_one_1
  have arithmetic_compatibility_of_three_comparisons : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by rw [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]; rfl
  have u₃ : E'.u 3 (1, -1) = (a + c : ℕ) := by simp [hu, add_comm]
  have star := (hC E' (1, -1) ν (fun v => if v = 3 then finite_place_sum_bound (a + c) else ∅) isCoprime_one_left (pt ▸ off)
    (fun v w hvw => by by_cases wed_100 : v = 3 <;> simp [wed_100, show v = 3 → w ≠ 3 from fun e e' => hvw (e.trans e'.symm)])
    (fun v => by
      split_ifs
      exacts [h.ideal_sheaf_local_coordinate_form (dvd_mul_left _ _) hac, Finset.disjoint_empty_left _])).1
  have ln : finite_prime_weight_1 (finite_place_sum_bound (a + c)) (a + c : ℕ) = Real.log (a + c : ℕ) := by
    simp only [finite_prime_weight_1, ← sum_log_prime_mul_valuation_eq_log hac, mul_comm]
  have h_loc_16259 : ∀ u, finite_prime_weight_1 ∅ u = 0 := fun _ => Finset.sum_empty
  have ht₀ : ht (1, -1) = 0 := by simp [ht]
  simp only [pt, fib, arithmetic_compatibility_of_three_comparisons, degree_filtration_congr hg hz hR, hz, hR, h.range, Fin.sum_univ_four, Fin.reduceEq, reduceIte, u₃, ln,
    h_loc_16259, ht₀, ← interval_endpoint_difference_bound hac, Finset.sum_empty, mul_zero, zero_mul, zero_add, add_zero] at star
  have hp : ((1, -1) : ℚ × ℚ) ≠ 0 := h.uniform_criterion_one_neg_one_1.1
  have scaled_pair_sum : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (1, -1)) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion h.uniform_criterion_one_neg_one_1 ▸ E.integral_filtration_at_infty hp
  have mean : (E.exi_113 (1, -1)).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := E.fiber_value_eq_of_criterion h.uniform_criterion_one_neg_one_1 ▸ E.projection_weight_eq_sum_1 hp
  have local_exponent_sum_sub_correction := (abs_le.1 (abs_weighted_bound_le_log (Int.natCast_ne_zero.2 hac) (E.exi_113 (1, -1)) (E.z 3))).2
  rw [Int.cast_natCast, Nat.abs_cast] at local_exponent_sum_sub_correction
  have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero h.map_c_four_cube_ne_c_six_sq)
  have low : Real.log c ≤ Real.log (a + c : ℕ) := Real.log_le_log hc (by exact_mod_cast Nat.le_add_left c a)
  have high : Real.log (a + c : ℕ) ≤ Real.log 2 + Real.log c := by
    rw [← Real.log_mul two_ne_zero hc.ne']
    refine Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hac) ?_
    exact_mod_cast (by have := h.add; omega : a + c ≤ 2 * c)
  have n₀ := mul_nonneg (matrix_norm_nonneg (E.z 3).exists_maximal_ideal_of_valuation) (matrix_norm_nonneg (E.exi_113 (1, -1)).exists_maximal_ideal_of_valuation)
  have n₁ := mul_le_mul (size_le_of_bounded_filtration h.bounded_integral_filtration_at_three) (size_le_of_bounded_filtration scaled_pair_sum) (matrix_norm_nonneg _) R₁.cast_nonneg
  have m₀ : 0 ≤ (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 (1, -1)).mul_volume_ball_le_lintegral_of_circle_average) * (R₁ - (E.z 3).mul_volume_ball_le_lintegral_of_circle_average) :=
    mul_nonneg (by linarith [(abs_le.1 (abs_projection_le_of_bounded scaled_pair_sum)).1]) (by linarith [(abs_le.1 (abs_projection_le_of_bounded h.bounded_integral_filtration_at_three)).2])
  have h₁ := mul_le_mul_of_nonneg_right low m₀
  have h₂ := mul_le_mul_of_nonneg_right high n₀
  have h₃ := mul_le_mul_of_nonneg_left n₁ (Real.log_nonneg one_le_two)
  rw [← mean]
  simp only [cons_val] at star
  rw [arithmetic_compatibility_of_three_comparisons] at star
  linarith

end CoprimeSumHypotheses
end IntegralMatrices
end Ari_102
