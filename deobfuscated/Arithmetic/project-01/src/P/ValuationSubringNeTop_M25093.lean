import P.ValuationNeighborhoodCondition_M17130
import P.TotalDegreeMulLeOfAddLe_M24563
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.R
open Matrix Complex Filter Topology SiegelGeometry.number_field_prime_condition_16
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
variable {g : ℕ}

theorem scaled_matrix_action (l : ℕ) (τ : WittCoordinateLift g) (a : IntegralLieBracketBasis g) : theta_coefficient_1 (2 * l) τ a = period_point_functional τ (((4 * l : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) := by
  rw [← transform_div_nat, theta_coefficient_1]; congr 1; ext i; push_cast; ring
theorem eventually_matrix_compatible : ∀ᶠ u in comap im atTop, u ∈ matrix_point_compatibility := (eventually_gt_atTop (0 : ℝ)).comap im
theorem valuation_subring_ne_top : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem exists_integer_of_phase_translation {f : ℂ → ℂ} {q : ℚ} (h : rational_growth_condition f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ matrix_point_compatibility, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := valuation_subring_ne_top
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine exists_int_of_ex_eq_one (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [eventually_matrix_compatible] with u hu
  have := ex_pow_succ_ne_zero (q * n)
  rw [Function.comp, H u hu, mul_add, determinant_product_equations_add, determinant_product_equations_add]; field_simp

theorem phase_congruence_action (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) : intermediate_valuation_condition_50 := by
  rintro g M ⟨h_lt_382, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl h_loc_3483 - - hR lie_103 commuting_matrix_polynomial_relation hτ hz hN ha
  obtain ⟨N₀, hlo_118⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := eliminant_invariant_of_congruent l1 (N := 2) (Or.inl hR)
  rw [hlo_118, add_sub_cancel_left] at lie_103 commuting_matrix_polynomial_relation ⊢
  have hH : ∀ u ∈ matrix_point_compatibility, ∀ n : ℕ, u + n ∈ matrix_point_compatibility := fun u hu n => by simpa [matrix_point_compatibility] using hu
  have it : ∀ u ∈ matrix_point_compatibility, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, period_point_functional (τ u) y =
      κ * period_point_functional (τ (u + (n * e : ℕ))) (y + (n : ℂ) • com_124 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := quadratic_matrix_transformation l1 exists_square_decomposition_of_quartic R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, hlo_118, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, lie_103, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := exists_integer_of_phase_translation hz e (a := 0) fun u hu => by rw [ex_zero_2, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ h_lt_382 : 4 ∣ M)
  have hlo_200 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have first_period_eq : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : IntegralLieBracketBasis g, ((map_aeval_eq_zero_of_ker_le (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, h_ne_zero_248, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := exists_integer_of_phase_translation hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have IsHypersurfacePresentation := approximate_translations_of_small_range l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := rescaled_vector_mem hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • com_124 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (N₀ *ᵥ X) := by
        rw [mulVec_smul, complexify_matrix_mul_vec_eq, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : power_series_order_ideal g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [bounded_doubled_coordinates, scaled_matrix_action, theta_value_eq_scaled_eval]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, IsHypersurfacePresentation.theta_add_two_smul (nat_smul_mem_adjoint_orbit _ (integer_frequency_mem _)), e2,
        IsHypersurfacePresentation.eve_101 hy (nat_smul_mem_adjoint_orbit l (smul_mul_vec_mem_of_integral _ hy)), mul_div_assoc, separator_smul_left, separator_smul_right, exists_integral_adjoint_separator, complexify_matrix_mul_vec_eq, cast_dot_product]
      congr 2
      rw [map_aeval_eq_zero_of_ker_le]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have h_loc_16803 : (D : ℂ) * q = k * s₀ := by exact_mod_cast h_ne_zero_248
    have e1 : D * M' ^ 2 * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * h_loc_16803
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ X) X + 32 * j * map_aeval_eq_zero_of_ker_le (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have spe_100 := congrArg (Int.cast : ℤ → ZMod l) e2
    have finite_prime_condition_of_max_valuation_diff : ((map_aeval_eq_zero_of_ker_le (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ a) a := by
      simp only [hX, map_aeval_eq_zero_of_ker_le, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have integral_polynomial_hypothesis_of_aux_conditions : map_aeval_eq_zero_of_ker_le (W *ᵥ a) a = s * map_aeval_eq_zero_of_ker_le (N₀ *ᵥ a) a + 2 * j * map_aeval_eq_zero_of_ker_le (N *ᵥ a) a := by
      simp only [hW, map_aeval_eq_zero_of_ker_le, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, finite_prime_condition_of_max_valuation_diff,
      zero_mul] at spe_100
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [integral_polynomial_hypothesis_of_aux_conditions]; push_cast; linear_combination spe_100
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : IntegralLieBracketBasis g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, map_aeval_eq_zero_of_ker_le, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left commuting_matrix_polynomial_relation
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have mul_vec_eq_zero_of_det_ne_zero : lie_representation_of_adjoint_generation l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have le_one_sub_inv_mul := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at le_one_sub_inv_mul
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 le_one_sub_inv_mul
    refine mul_left_cancel₀ h2 ?_
    rw [integer_representation_apply, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + le_one_sub_inv_mul
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have determinant_product_equations_of_pos : lie_representation_of_adjoint_generation l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, mul_vec_eq_zero_of_det_ne_zero, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at determinant_product_equations_of_pos
  exact congrFun (congrFun determinant_product_equations_of_pos i') i

end SiegelGeometry.weighted_degree_sequence_condition.R
