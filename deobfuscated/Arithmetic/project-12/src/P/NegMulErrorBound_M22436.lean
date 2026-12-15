import P.SymmetricShearConjugation_M57971

namespace w_arith.ValueGroupArithmetic
open w_arith.PolyValuations

namespace GradedFractionGenerators
variable {κ : Type} [Field κ] {G : GradedFractionGenerators κ} {t : κ}

theorem exists_affine_fourth_power_repr {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ power_growth_estimate_of_le_pow ∈ G.C, X = n1 * t ^ 4 + power_growth_estimate_of_le_pow := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.hom_200.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := presentation_support_restriction (n := 3) (j := 0) (top_self_pow 3) g1 hy' e1
  have spe_100 : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := presentation_support_restriction (n := 4) (j := 0) (top_self_pow 4) hy ((hX.add h0).mono (by norm_num)) spe_100
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem exists_group_coefficients {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (rea_104 : G.H t 2 r2) (period_growth : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ power_growth_estimate_of_le_pow ∈ G.C, r1 = j * t ^ 2 + power_growth_estimate_of_le_pow ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have coordinate_variable : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.block_mem_lie_algebra_iff period_growth).mul (H.hom_200.pow 2)).add hr1).add ((H.hom_200.pow 2).mul rea_104)).mono (by norm_num)
  obtain ⟨n1, d1, power_growth_estimate_of_le_pow, d2, residue_coordinate_1⟩ := exists_affine_fourth_power_repr coordinate_variable hy hy' e
  have e1 : r1 + power_growth_estimate_of_le_pow = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination residue_coordinate_1 + (power_growth_estimate_of_le_pow - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.block_mem_lie_algebra_iff d1).mul (H.hom_200.pow 2)).add rea_104).add (H.block_mem_lie_algebra_iff period_growth)).mono (by norm_num)
  have hj := (presentation_support_restriction (n := 2) (j := 0) (top_self_pow 2) g2 ((hr1.add (H.block_mem_lie_algebra_iff d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, power_growth_estimate_of_le_pow, d2, by linear_combination e1 - power_growth_estimate_of_le_pow * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end GradedFractionGenerators

theorem add_le_iterate_max_succ_2 (p q : ℝ) : arithmetic_function_family_of_intertwining p * arithmetic_function_family_of_intertwining q = arithmetic_function_family_of_intertwining (p + q) := by
  unfold arithmetic_function_family_of_intertwining; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [AttainedValuationBound K t]
local notation "A" => complex_function_subalgebra K t
local notation "T" => hom_200 K t

namespace BlockMatrixModel
variable (C : BlockMatrixModel K t)
include C

theorem factor_ninth_power_right {k₀ k k' : A} (c0 : PeriodGrowthBounds k₀) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (h_arg_6736 : PeriodGrowthBounds k') :
    ∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  have gp := C.gp
  have cross_difference_mem := C.cross_difference_mem
  have second_coordinate_symmetry := C.second_coordinate_symmetry
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.loc_100

theorem factor_ninth_power_left {k₀ k k' : A} (c0 : PeriodGrowthBounds k₀) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (h_arg_6736 : PeriodGrowthBounds k') :
    ∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have exists_uniform_factorial_threshold := C.exists_uniform_factorial_threshold
  have exists_factorial_unit_threshold_of_std := C.exists_factorial_unit_threshold_of_std
  have gp := C.gp
  have cross_difference_mem := C.cross_difference_mem
  have second_coordinate_symmetry := C.second_coordinate_symmetry
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.loc_100 + k₀ * C.x * C.z * C.eq

theorem neg_mul_error_bound (k₀ k k' : A) (h1 : o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ arithmetic_function_family_of_intertwining (7 / 4)) (h2 : o153732 (C.p - k₀ * C.x * C.z) ≤ arithmetic_function_family_of_intertwining (3 / 2)) :
    o153732 (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ arithmetic_function_family_of_intertwining (13 / 4) := by
  rw [operator_neg]
  calc _ ≤ _ := sum_compl_coordinates_mul_nonneg_1 _ _
    _ ≤ arithmetic_function_family_of_intertwining (7 / 4) * arithmetic_function_family_of_intertwining (3 / 2) := mul_le_mul h1 h2 (exists_finite_order_perturbation _) (arithmetic_family_pos _).le
    _ = arithmetic_function_family_of_intertwining (13 / 4) := by rw [add_le_iterate_max_succ_2]; norm_num

theorem exists_bounded_configuration {k₀ k k' : A} (c0 : PeriodGrowthBounds k₀) (arithmetic_analytic_parametrization_base_change : PeriodGrowthBounds k) (h_arg_6736 : PeriodGrowthBounds k')
    (h1 : o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ arithmetic_function_family_of_intertwining (7 / 4)) (h2 : o153732 (C.p - k₀ * C.x * C.z) ≤ arithmetic_function_family_of_intertwining (3 / 2)) :
    (∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ o153732 (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ arithmetic_function_family_of_intertwining (13 / 4)) ∧
    ∃ y y', configuration_permutation_subgroup 3 y ∧ configuration_permutation_subgroup 3 y' ∧ o153732 (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ arithmetic_function_family_of_intertwining (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.factor_ninth_power_right c0 arithmetic_analytic_parametrization_base_change h_arg_6736
  obtain ⟨u, u', f, f', e'⟩ := C.factor_ninth_power_left c0 arithmetic_analytic_parametrization_base_change h_arg_6736
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.neg_mul_error_bound k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.neg_mul_error_bound k₀ k k' h1 h2⟩
end BlockMatrixModel

end w_arith.ValueGroupArithmetic
