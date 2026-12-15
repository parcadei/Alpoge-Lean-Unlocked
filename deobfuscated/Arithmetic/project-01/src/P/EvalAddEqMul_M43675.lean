import Mathlib
import P.DistLeOfRareResidueError_M16618
set_option autoImplicit false

noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex

variable {ι : Type} [Fintype ι]

private lemma eval_add_eq_mul (s t : ℝ) : eval_product_coeff_relation (s + t) = eval_product_coeff_relation s * eval_product_coeff_relation t := by
  unfold eval_product_coeff_relation; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma phase_add_int (t : ℝ) (k : ℤ) : eval_product_coeff_relation (t + k) = eval_product_coeff_relation t := by
  rw [eval_add_eq_mul]
  have : eval_product_coeff_relation k = 1 := by
    unfold eval_product_coeff_relation
    rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
  rw [this, mul_one]

private lemma phase_neg_mul (t : ℝ) : eval_product_coeff_relation (-t) * eval_product_coeff_relation t = 1 := by
  rw [← eval_add_eq_mul, neg_add_cancel]; unfold eval_product_coeff_relation; simp

private lemma adjoint_separator_add_left_2 (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E (x + y) z = exists_integral_adjoint_separator E x z + exists_integral_adjoint_separator E y z := by
  simp [exists_integral_adjoint_separator, add_dotProduct]

private lemma separator_triangle_inequality (E : Matrix ι ι ℤ) (x y z : ι → ℝ) :
    exists_integral_adjoint_separator E x (y + z) = exists_integral_adjoint_separator E x y + exists_integral_adjoint_separator E x z := by
  simp [exists_integral_adjoint_separator, mulVec_add, dotProduct_add]

private lemma pairing_smul_left_7 (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    exists_integral_adjoint_separator E (c • x) y = c * exists_integral_adjoint_separator E x y := by
  simp [exists_integral_adjoint_separator, smul_dotProduct]

private lemma pairing_smul_right (E : Matrix ι ι ℤ) (c : ℝ) (x y : ι → ℝ) :
    exists_integral_adjoint_separator E x (c • y) = c * exists_integral_adjoint_separator E x y := by
  simp [exists_integral_adjoint_separator, mulVec_smul, dotProduct_smul]

private lemma adjoint_separator_skew {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) (x y : ι → ℝ) : exists_integral_adjoint_separator E x y = -exists_integral_adjoint_separator E y x := by
  unfold exists_integral_adjoint_separator
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, ← transpose_map, hE,
    Matrix.map_neg _ (fun a => Int.cast_neg a), neg_mulVec, dotProduct_neg]

private lemma pairing_integer_coordinates (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    exists_integral_adjoint_separator E (mixed_monomial_coordinate a) (mixed_monomial_coordinate b) = ((a ⬝ᵥ (E *ᵥ b) : ℤ) : ℝ) := by
  simp [exists_integral_adjoint_separator, mixed_monomial_coordinate, dotProduct, mulVec]

private lemma theta_translate_eq_scalar_mul {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : PeriodUniformization E (mixed_monomial_coordinate a) θ = s • θ) (q : ι → ℝ) :
    θ (q + mixed_monomial_coordinate a) = s * eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) q / 2) * θ q := by
  have h := congrFun hs q
  simp only [PeriodUniformization, Pi.smul_apply, smul_eq_mul] at h
  rw [neg_div]
  linear_combination eval_product_coeff_relation (-(exists_integral_adjoint_separator E (mixed_monomial_coordinate a) q / 2)) * h - θ (q + mixed_monomial_coordinate a) * phase_neg_mul (exists_integral_adjoint_separator E (mixed_monomial_coordinate a) q / 2)

private lemma theta_period_translation_3 (hA : uniform_lie_comparison) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : EvenAutomorphicFunctionConditions E J θ) (μ : ι → ℤ) (p : ι → ℝ) :
    θ (p + (2 : ℝ) • mixed_monomial_coordinate μ) = eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate μ) p) * θ p := by
  have hT : PeriodUniformization E (mixed_monomial_coordinate μ) (PeriodUniformization E (mixed_monomial_coordinate μ) θ) = θ := by
    rcases hθ.eve_101 μ with h | h <;> rw [h]
    · exact h
    · have : PeriodUniformization E (mixed_monomial_coordinate μ) (-θ) = -PeriodUniformization E (mixed_monomial_coordinate μ) θ := by funext x; simp [PeriodUniformization]
      rw [this, h, neg_neg]
  have h1 := (hA ι E J).1 (mixed_monomial_coordinate μ) (mixed_monomial_coordinate μ) θ
  have h0 : exists_integral_adjoint_separator E (mixed_monomial_coordinate μ) (mixed_monomial_coordinate μ) = 0 := by
    have := adjoint_separator_skew hθ.cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable (mixed_monomial_coordinate μ) (mixed_monomial_coordinate μ); linarith
  rw [hT, h0, zero_div, show eval_product_coeff_relation 0 = 1 by unfold eval_product_coeff_relation; simp, one_smul] at h1
  have h3 := congrFun h1 p
  simp only [PeriodUniformization] at h3
  rw [adjoint_separator_add_left_2, show (exists_integral_adjoint_separator E (mixed_monomial_coordinate μ) p + exists_integral_adjoint_separator E (mixed_monomial_coordinate μ) p) / 2 = exists_integral_adjoint_separator E (mixed_monomial_coordinate μ) p by ring] at h3
  rw [two_smul, h3, ← mul_assoc, phase_neg_mul, one_mul]

omit [Fintype ι] in
private lemma exists_residue_error_multiple (N : ℕ) (hN : 0 < N) (a : ι → ℤ) :
    ∃ c : ι → ℤ, ∀ i, (((dist_le_of_rare_residue_error N a i).val : ℕ) : ℤ) = a i + 2 * (N : ℤ) ^ 2 * c i := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  refine ⟨fun i => -(a i / (2 * (N : ℤ) ^ 2)), fun i => ?_⟩
  simp only [dist_le_of_rare_residue_error]
  rw [ZMod.val_intCast]
  push_cast
  linear_combination Int.emod_add_mul_ediv (a i) (2 * (N : ℤ) ^ 2)

private lemma period_uniformization_mod_lattice (hA : uniform_lie_comparison) [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} (hθ : EvenAutomorphicFunctionConditions E J θ) (N : ℕ) (hN : 0 < N) (a b coeff_add_2 valuation_det_le_of_span : ι → ℤ) :
    PeriodUniformization E (exists_fraction_of_adjoin_eq N (a + (2 * (N : ℤ) ^ 2) • coeff_add_2)) θ (exists_fraction_of_adjoin_eq N (b + (2 * (N : ℤ) ^ 2) • valuation_det_le_of_span)) =
      PeriodUniformization E (exists_fraction_of_adjoin_eq N a) θ (exists_fraction_of_adjoin_eq N b) := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hx : ∀ u c : ι → ℤ,
      exists_fraction_of_adjoin_eq N (u + (2 * (N : ℤ) ^ 2) • c) = (N : ℝ)⁻¹ • mixed_monomial_coordinate u + (2 * N : ℝ) • mixed_monomial_coordinate c := by
    intro u c; funext i; simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate]; field_simp
  have hf : ∀ u : ι → ℤ, exists_fraction_of_adjoin_eq N u = (N : ℝ)⁻¹ • mixed_monomial_coordinate u := by
    intro u; funext i; simp [exists_fraction_of_adjoin_eq, mixed_monomial_coordinate, div_eq_inv_mul]
  set μ : ι → ℤ := fun i => N * (coeff_add_2 i + valuation_det_le_of_span i)
  have hμ : mixed_monomial_coordinate μ = (N : ℝ) • (mixed_monomial_coordinate coeff_add_2 + mixed_monomial_coordinate valuation_det_le_of_span) := by funext i; simp [μ, mixed_monomial_coordinate]
  have h_loc_9650 : (N : ℝ)⁻¹ • mixed_monomial_coordinate b + (2 * N : ℝ) • mixed_monomial_coordinate valuation_det_le_of_span + ((N : ℝ)⁻¹ • mixed_monomial_coordinate a + (2 * N : ℝ) • mixed_monomial_coordinate coeff_add_2)
      = ((N : ℝ)⁻¹ • mixed_monomial_coordinate b + (N : ℝ)⁻¹ • mixed_monomial_coordinate a) + (2 : ℝ) • mixed_monomial_coordinate μ := by
    rw [hμ]; funext i; simp; ring
  rw [hx, hx, hf, hf]
  simp only [PeriodUniformization]
  rw [h_loc_9650, theta_period_translation_3 hA hθ, ← mul_assoc]
  congr 1
  conv_rhs => rw [← phase_add_int _ (a ⬝ᵥ (E *ᵥ valuation_det_le_of_span) + 2 * (N : ℤ) ^ 2 * (coeff_add_2 ⬝ᵥ (E *ᵥ valuation_det_le_of_span))
    - coeff_add_2 ⬝ᵥ (E *ᵥ a) - valuation_det_le_of_span ⬝ᵥ (E *ᵥ b) - valuation_det_le_of_span ⬝ᵥ (E *ᵥ a))]
  rw [← eval_add_eq_mul, hμ]
  congr 1
  simp only [adjoint_separator_add_left_2, separator_triangle_inequality, pairing_smul_left_7, pairing_smul_right, pairing_integer_coordinates]
  push_cast
  field_simp
  ring

private lemma period_uniformization_translate {E : Matrix ι ι ℤ} (hE : Eᵀ = -E) {θ : (ι → ℝ) → ℂ} {a : ι → ℤ} {s : ℂ}
    (hs : PeriodUniformization E (mixed_monomial_coordinate a) θ = s • θ) (p y : ι → ℝ) (k : ℤ) (hk : exists_integral_adjoint_separator E y (mixed_monomial_coordinate a) = k) :
    PeriodUniformization E y θ (p + mixed_monomial_coordinate a) = s * eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) p / 2) * PeriodUniformization E y θ p := by
  simp only [PeriodUniformization]
  rw [add_right_comm, theta_translate_eq_scalar_mul hs]
  have key : eval_product_coeff_relation (exists_integral_adjoint_separator E y (p + mixed_monomial_coordinate a) / 2) * eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) (p + y) / 2)
      = eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) p / 2) * eval_product_coeff_relation (exists_integral_adjoint_separator E y p / 2) := by
    conv_rhs => rw [← eval_add_eq_mul, ← phase_add_int _ k]
    rw [← eval_add_eq_mul]; congr 1
    rw [separator_triangle_inequality, separator_triangle_inequality, adjoint_separator_skew hE (mixed_monomial_coordinate a) y, hk]; ring
  linear_combination (s * θ (p + y)) * key

theorem differential_extension_of_lie_comparison : uniform_lie_comparison → automorphic_period_and_dual_lattice_laws := by
  intro hA ι _ _ E J θ hθ
  refine ⟨fun N hN a b => ?_, fun L p a ha => ?_, fun L N' y hN' hL hy => ?_⟩
  · obtain ⟨coeff_add_2, hca⟩ := exists_residue_error_multiple N hN a
    obtain ⟨valuation_det_le_of_span, hcb⟩ := exists_residue_error_multiple N hN b
    have complex_linear_part_basis : (fun i => (((dist_le_of_rare_residue_error N a i).val : ℕ) : ℤ)) = a + (2 * (N : ℤ) ^ 2) • coeff_add_2 := by
      funext i; simp [hca i]
    have antilinear_part_eq : (fun i => (((dist_le_of_rare_residue_error N b i).val : ℕ) : ℤ)) = b + (2 * (N : ℤ) ^ 2) • valuation_det_le_of_span := by
      funext i; simp [hcb i]
    simp only [projective_residue_value]
    rw [complex_linear_part_basis, antilinear_part_eq]
    exact period_uniformization_mod_lattice hA hθ N hN a b coeff_add_2 valuation_det_le_of_span
  · rcases hθ.eve_101 a with h | h
    · refine ⟨1 * eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact period_uniformization_translate hθ.cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable (by rw [h, one_smul]) p y k hk
    · refine ⟨-1 * eval_product_coeff_relation (-exists_integral_adjoint_separator E (mixed_monomial_coordinate a) p / 2), fun y hy => ?_⟩
      obtain ⟨k, hk⟩ := hy a ha
      exact period_uniformization_translate hθ.cont_diff_and_polynomial_of_linear_generators.ad_kernel_stable (by rw [h, neg_one_smul]) p y k hk
  · have h_loc_108 : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E hθ.cont_diff_and_polynomial_of_linear_generators.exists_universal_support_polynomial
    have hR : E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ) = 1 := by
      have h := congrArg (Int.castRingHom ℝ).mapMatrix h_loc_108
      rwa [map_mul, map_one] at h
    have hz : ∀ j, ∃ z : ℤ, exists_integral_adjoint_separator E y (mixed_monomial_coordinate (N' • Pi.single j 1)) = z := fun j => hy _ (hL _)
    choose z hz using hz
    have wed_100 : (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ)) = mixed_monomial_coordinate z := by
      funext j
      have hs : mixed_monomial_coordinate (N' • Pi.single j 1 : ι → ℤ) = (N' : ℝ) • Pi.single j 1 := by
        funext i; simp [mixed_monomial_coordinate, Pi.single_apply]
      rw [Pi.smul_apply, smul_eq_mul]
      simp only [mixed_monomial_coordinate] at hz ⊢
      rw [← hz j]
      change _ = exists_integral_adjoint_separator E y (mixed_monomial_coordinate (N' • Pi.single j 1 : ι → ℤ))
      rw [hs, pairing_smul_right]
      unfold exists_integral_adjoint_separator
      rw [dotProduct_mulVec, dotProduct_single, mul_one]
    refine ⟨vecMul z E⁻¹, ?_⟩
    have hy' : (N' : ℝ) • y = mixed_monomial_coordinate (vecMul z E⁻¹) := by
      calc (N' : ℝ) • y
          = (N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ) * (E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [hR, vecMul_one]
        _ = vecMul ((N' : ℝ) • vecMul y (E.map (Int.cast : ℤ → ℝ))) ((E⁻¹).map (Int.cast : ℤ → ℝ)) := by
            rw [← vecMul_vecMul, smul_vecMul]
        _ = mixed_monomial_coordinate (vecMul z E⁻¹) := by
            rw [wed_100]; funext k; simp [mixed_monomial_coordinate, vecMul, dotProduct]
    have h_loc_21775 : (N' : ℝ) ≠ 0 := by positivity
    funext i
    have := congrFun hy' i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [exists_fraction_of_adjoin_eq]
    rw [← show (mixed_monomial_coordinate (vecMul z E⁻¹)) i = ((vecMul z E⁻¹ i : ℤ) : ℝ) from rfl, ← this]
    field_simp

end MatrixSubmoduleGeometry
