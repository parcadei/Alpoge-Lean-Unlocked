import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.DetDenNeZero_M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

noncomputable section

theorem exists_primitive_quadratic_relation (τ : ℂ) (a0 exi_122 c0 : ℤ) (ha0 : a0 ≠ 0)
    (hq : (a0 : ℂ) * τ ^ 2 + (exi_122 : ℂ) * τ + (c0 : ℂ) = 0) :
    ∃ a b c : ℤ, 0 < a ∧ (∀ e : ℤ, e ∣ a → e ∣ b → e ∣ c → IsUnit e) ∧
      (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 := by
  obtain ⟨a1, evr_100, c1, k, hk, rfl, rfl, rfl, hp⟩ := EllipticFunctionArithmetic.J.ModularLinearIndependence.exists_primitive_integer_triple (b := exi_122) (c := c0) ha0
  have tangent_size_one_of_height_axioms : (a1 : ℂ) * τ ^ 2 + (evr_100 : ℂ) * τ + (c1 : ℂ) = 0 := by
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have e : (k : ℂ) * ((a1 : ℂ) * τ ^ 2 + (evr_100 : ℂ) * τ + (c1 : ℂ)) = 0 := by
      push_cast at hq
      linear_combination hq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hk'
    · exact e
  have harnack_imaginary_part : a1 ≠ 0 := by
    rintro rfl
    exact ha0 (by simp)
  rcases lt_or_gt_of_ne harnack_imaginary_part with h | h
  · refine ⟨-a1, -evr_100, -c1, by omega, fun e h1 h2 h3 => hp e ((dvd_neg).mp h1) ((dvd_neg).mp h2)
      ((dvd_neg).mp h3), ?_⟩
    push_cast
    linear_combination -tangent_size_one_of_height_axioms
  · exact ⟨a1, evr_100, c1, h, hp, tangent_size_one_of_height_axioms⟩

theorem admissible_vector_mono {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {m n : ℕ} (h : m ≤ n) :
    residue_matrix_condition_6.is_admissible_complex_vector A B m ≤ residue_matrix_condition_6.is_admissible_complex_vector A B n := by
  unfold residue_matrix_condition_6.is_admissible_complex_vector
  apply Nat.ceil_mono
  have hmn : (6 * (m : ℝ)) ≤ 6 * (n : ℝ) := by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    linarith
  have hp : (6 * (m : ℝ)) ^ (B + 4) ≤ (6 * (n : ℝ)) ^ (B + 4) :=
    pow_le_pow_left₀ (by positivity) hmn _
  have h_loc_22508 : (0 : ℝ) ≤ 1024 * A := by linarith
  exact mul_le_mul_of_nonneg_left hp h_loc_22508

theorem discriminant_error_absorption {A : ℝ} (hA : 0 ≤ A) (B : ℕ) {d' d : ℕ} (h : d' ≤ 12 * d) {C : ℝ} (hC : 0 ≤ C) :
    (8 * (6 * (d' : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d') : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C) ^ 4 ≤ log_product_ratio_le_matrix_bound A B d C := by
  unfold log_product_ratio_le_matrix_bound
  have h1 : 6 * (d' : ℝ) ≤ 72 * (d : ℝ) := by
    have : (d' : ℝ) ≤ 12 * d := by exact_mod_cast h
    linarith
  have h2 : (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d') : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) := by
    exact_mod_cast admissible_vector_mono hA B (by omega)
  have h3 : (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d') : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _
  have h4 : 6 * (d' : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d') : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤
      72 * (d : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero :=
    mul_le_mul h1 h3 (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
  have h5 : 8 * (6 * (d' : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * d') : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C ≤
      8 * (72 * (d : ℝ)) * (residue_matrix_condition_6.is_admissible_complex_vector A B (72 * d) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + C := by
    nlinarith
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)) hC) h5 4

theorem level_subgroup_of_integral_conditions (hr : weierstrass_integral_model) (hh : weierstrass_coordinate_condition_4) : level_subgroup := by
  obtain ⟨C, analytic_geometry, hC⟩ := hh
  refine ⟨C, analytic_geometry, ?_⟩
  intro A B hA hU F hF x hx commute_adjoin_of_commute_pow
  obtain ⟨τ, a0, exi_122, c0, ha0, tan_101, rfl⟩ := commute_adjoin_of_commute_pow
  obtain ⟨a, b, c, ha, hp, hq⟩ := exists_primitive_quadratic_relation (τ : ℂ) a0 exi_122 c0 ha0 tan_101
  have hτ : (τ : ℂ) ∈ matrix_point_compatibility := τ.im_pos
  have h_loc_3099 : complex_differential_factor (τ : ℂ) ∈ F := by rw [complex_restrict_upper_half_plane]; exact hx
  obtain ⟨F', h_le_4701, h_arg_2353, exists_weighted_homogeneous_monic_relation, hj, r, h_loc_11683, rea_104⟩ := hr F hF τ a b c hτ ha hp hq h_loc_3099
  have h_mem_772 : (a : ℂ) * τ ∈ matrix_point_compatibility := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_loc_11683, by rw [rea_104, hD]⟩
  have noe_100 := hC A B hA hU F' h_arg_2353 ((a : ℂ) * τ) b (a * c) h_mem_772 hq' hj hsq
  rw [hD] at noe_100
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := EllipticFunctionArithmetic.J.polynomial_matrix_condition_holds_2.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := EllipticFunctionArithmetic.J.polynomial_matrix_condition_holds_2.2.1.1 (EllipticFunctionArithmetic.J.binary_integral_matrix a b c κ) τ τ hτ hM
  rw [EllipticFunctionArithmetic.J.ModularLinearIndependence.gram_factor_eq_one hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [complex_restrict_upper_half_plane] at hrel
  set g := (EllipticFunctionArithmetic.J.binary_integral_matrix a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_loc_11898 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_loc_11898]
  have h_loc_4268 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans h_loc_4268 (le_trans noe_100 (discriminant_error_absorption (by linarith) B exists_weighted_homogeneous_monic_relation analytic_geometry))

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

namespace EllipticFunctionArithmetic.G

theorem level_subgroup_of_arithmetic_bounds (hr : weierstrass_integral_model) (hh : weierstrass_coordinate_condition_4) : level_subgroup := WeierstrassCoordinates_2.level_subgroup_of_integral_conditions hr hh

end EllipticFunctionArithmetic.G
