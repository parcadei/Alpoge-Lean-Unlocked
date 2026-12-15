import P.AnalyticAtMatrixOf_M60607
import P.ExplicitInequalities_M86570
import P.ExistsPrimeKernelFactor_M89915
import P.TensorLawOfRatioCover_M49108
import P.ImHermitianMulVec_M67690
import P.TangentMinorCrossIdentity_M68913
import P.TenVariableDegreeInduction_M48934

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K Eff_100 Matrix CategoryTheory
open scoped ComplexOrder

namespace dedekind_prime_ideal_condition_2

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def gram_form_eq_quadratic_of_sum (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * DualLieFrames.T.weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω a)) * ϑ (N *ᵥ eve_101 Ω a) i

theorem weighted_product_scaled_congruence (z y : Fin g → ℂ) :
    DualLieFrames.T.weighted_product_bound ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * DualLieFrames.T.weighted_product_bound H (N *ᵥ z) (N *ᵥ y) := by
  simp only [DualLieFrames.T.weighted_product_bound, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem integral_of_derivation_valuation_bounds (h_mem_2487 : Adj_101 Ω) (norm_pairing_le_of_orthogonal : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (DualLieFrames.T.weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω b)).im = sym a b) (i : Fin m) : DifferentiablePointGerm Ω 1 (gram_form_eq_quadratic_of_sum Ω N H ϑ i) := by
  have h_loc_17205 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N norm_pairing_le_of_orthogonal).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := DualLieFrames.T.SmoothMorphisms.integral_of_derivation_valuation_bounds h_mem_2487 h_loc_17205 fun a b => by
    rw [weighted_product_scaled_congruence, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [gram_form_eq_quadratic_of_sum, f2, weighted_product_scaled_congruence, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem exists_lattice_multiplier {Λ : AddSubgroup (Fin g → ℂ)} (aeval_mem_span_of_quotient_span : DualLieFrames.T.ThetaTransformationLaw Λ H ϑ)
    (hs : ∀ a b, (DualLieFrames.T.weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ eve_101 Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, trdeg_of_independent_coordinate_polynomials 1 l (gram_form_eq_quadratic_of_sum Ω N H ϑ i) = χ • gram_form_eq_quadratic_of_sum Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := aeval_mem_span_of_quotient_span.eve_101 _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ eve_101 Ω a
  set y := N *ᵥ eve_101 Ω l
  have hs' : (DualLieFrames.T.weighted_product_bound H x y).im = sym a l := hs a l
  have e : N *ᵥ eve_101 Ω (a + l) = x + y := by rw [scale_estimate_add, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * DualLieFrames.T.weighted_product_bound H (x + y) (x + y)) *
      Complex.exp (Real.pi * (DualLieFrames.T.weighted_product_bound H x y + DualLieFrames.T.weighted_product_bound H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * DualLieFrames.T.weighted_product_bound H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, DualLieFrames.T.SmoothMorphisms.real_weighted_product_add, DualLieFrames.T.SmoothMorphisms.hermitian_pairing_swap_2 aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal x y]
    congr 1
    have c := Complex.sub_conj (DualLieFrames.T.weighted_product_bound H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [trdeg_of_independent_coordinate_polynomials, gram_form_eq_quadratic_of_sum, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end dedekind_prime_ideal_condition_2

theorem geometric_matrix_result : dedekind_prime_ideal_condition_2 := by
  intro K _ A e m c U t u hu
  have hΛ := dedekind_prime_ideal_condition_2.period_pair_of_uniformization hu
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, co⟩ := dedekind_prime_ideal_condition_2.exists_prime_kernel_factor c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, h_mem_2487, hN, k₀, ker, exp, hs⟩ :=
    dedekind_prime_ideal_condition_2.exists_period_matrices hΛ (dedekind_prime_ideal_condition_2.tensor_law_of_ratio_cover c hΛ aeval_mem_span_of_quotient_span co) (DualLieFrames.T.ThetaTransformationLaw.localized_indicator_weight_sub_eq aeval_mem_span_of_quotient_span hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ WittCoordinateLift A (e.comp (algebraMap K Alg_100)) :=
    .mk' (fun a => u (N *ᵥ eve_101 Ω a)) fun a b => by rw [scale_estimate_add, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := dedekind_prime_ideal_condition_2.gram_form_eq_quadratic_of_sum Ω N H ϑ
    exi_130 := h_mem_2487
    det_ne_zero := hN
    ne_zero := k₀
    coordinate_pow_eq_sum := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    exists_derivation_test_family := fun a => (AffineRatioCover.represents_in_ratio_cover.mem_homogeneous_relation_iff_smul (co (N *ᵥ eve_101 Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * DualLieFrames.T.weighted_product_bound H (N *ᵥ eve_101 Ω a) (N *ᵥ eve_101 Ω a))),
        funext fun _ => rfl⟩
    analytic_ball_subalgebra := dedekind_prime_ideal_condition_2.integral_of_derivation_valuation_bounds h_mem_2487 aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal aeval_mem_span_of_quotient_span.diff hs
    periodic := fun l h => dedekind_prime_ideal_condition_2.exists_lattice_multiplier aeval_mem_span_of_quotient_span hs h }⟩⟩

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
